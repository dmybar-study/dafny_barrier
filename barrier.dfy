// Визначення режимів роботи шлагбауму
datatype Mode = Normal          // Звичайний режим: відкривається за дозволом та виявленням авто
              | AlwaysClose     // Завжди закритий режим
              | AlwaysOpen      // Завжди відкритий режим

datatype State = Closed | Opening | Open | Closing 

// Клас моделі шлагбауму для формальної верифікації
class Barrier {

  var mode: Mode                  // Поточний режим роботи
  var state: State                // Поточний стан
  var dangerDetected: bool        // Чи не нічого не заважає під шлагбаумом (використовується тільки під час закриття)
  var carDetected: bool           // Чи виявлено автомобіль перед шлагбаумом
  var permissionGranted: bool     // Чи надано дозвіл на проїзд
  var openTicks: nat              // Лічильник тактів відкритості шлагбаума (використовується тільки, коли шлагбаум відкритий)
  var permissionTicks: nat        // Лічильник тактів дії дозволу (використовується тільки, коли наданий дозвіл)
  var movingTicks: nat                  // Поточний кут (кількість тактів у русі, якщо брати за точку відліку момент початку відкриття шлагбаума, тому
                                                   // якщо == 0, то шлагбаум закритий, 
                                                   // якщо == MAX_ANGLE, то шлагбаум повністю відкритий, 
                                                   // якщо проміжне значення, то шлагбаум у русі)
  const MAX_MOVING_TICKS: nat := 2       // Максимальний кут шлагбаума (умовна кількість тактів, 
                                                              // за яку шлагбаум повинен змінити поточний стан на протилежний)
  const MAX_OPEN_TICKS: nat := 2  // Максимальний час утримання шлагбауму відкритим
  const MAX_PERMISSION_TICKS: nat := 4  // Максимальний час дії дозволу

  // Предикат валідності стану: визначає інваріанти для кожного режиму
  predicate Valid()
    reads this
  {
    match mode 
      // У Normal режимі:
      case Normal => (
        match state 
          case Open => (

            // Шлагбаум не може бути відкритим без надання допуску
            permissionGranted

            // Шлагбаум не відкривається без авто
            && carDetected 

            // Шлагбаум відкритий обмежений час 
            && (0 <= openTicks <= MAX_OPEN_TICKS)

            // Шлагбаум зафіксований у відкритому положені
            && (movingTicks == MAX_MOVING_TICKS)

          )
          case Closed => (

            // Доступ має силу обмежений час при закритому шлагбаумі
            (permissionGranted ==> (0 <= permissionTicks <= MAX_PERMISSION_TICKS))

            // Закриття шлагбаума має відбутися безпечно
            && !dangerDetected

            // Шлагбаум зафіксований у закритому положені
            && (movingTicks == 0)
          )
          case Opening => (

            // Шлагбаум у проміжному положені
            (0 <= movingTicks < MAX_MOVING_TICKS)

            // Відкриття не може відбуватися без надання допуску
            && permissionGranted

            // Відкриття не може відбуватися без присутності авто
            && carDetected
          )
          case Closing => (

            // Шлагбаум у проміжному положені
            (0 < movingTicks <= MAX_MOVING_TICKS)

            // Під час закриття шлагбаума доступ не надається
            && !permissionGranted
          )
      ) 

      // У AlwaysClose режимі шлагбаум повинен бути завжди закритим або вже закриватися
      case AlwaysClose => (
        (state == Closed && !dangerDetected && (0 == movingTicks)) || (

        (state == Closing)

        && (0 < movingTicks <= MAX_MOVING_TICKS)

        )
      )
      
      // У AlwaysOpen режимі шлагбаум повинен бути завжди відкритим або вже відкриватися
      case AlwaysOpen => (
        (state == Open && (MAX_MOVING_TICKS == movingTicks)) || (

        (state == Opening)

        && (0 <= movingTicks < MAX_MOVING_TICKS)
        
        )
      ) 
  }

  method Update(
    newPermissionSignal: bool,   // Сигнал про надання доступу 
    newCarDetectedSignal: bool,  // Сигнал про виявлення авто перед шлагбаумом 
    newDangerSignal: bool        // Сигнал про присутність предметів, що можуть заважати закриттю шлагбаума
    )
    requires Valid()
    modifies this
    ensures Valid()
  {
    match mode
    case Normal => {
      match state
      case Open => {
        
        // Інкремент лічильників, якщо умови виконані
        openTicks := openTicks + 1;
        if permissionGranted {permissionTicks := permissionTicks + 1;}
        
        // Видача дозволу при новому сигналі
        if newPermissionSignal {
          GrantPermission();
        }
        
        // Виявлення нового авто
        if newCarDetectedSignal && !carDetected {
          DetectCar();
        }
        
        // Авто покинуло зону
        if !newCarDetectedSignal && carDetected{
          CarLeaves();
        }
        
        // Закриття: авто поїхало АБО перевищено ліміт часу відкритого стану
        if (!carDetected || (openTicks > MAX_OPEN_TICKS)) {      
    
          if permissionGranted {
            RemovePermission();
          }      

          state := Closing;
        }
      }
      case Closed => {

        // Видача дозволу при новому сигналі
        if newPermissionSignal {
          GrantPermission();
        }
        
        // Виявлення нового авто
        if newCarDetectedSignal && !carDetected {
          DetectCar();
        }
        
        // Авто покинуло зону
        if !newCarDetectedSignal && carDetected {
          CarLeaves();
        }
        
        // Скасування дозволу, якщо перевищено ліміт і шлагбаум закритий
        if (permissionTicks > MAX_PERMISSION_TICKS) && permissionGranted {
          RemovePermission();
        }
        
        // Відкриття при наявності дозволу, авто і закритого шлагбаума
        if permissionGranted && carDetected {       
          state := Opening;
        }
      }
      case Opening => {
        // Відкриваємо шлагбаум
        movingTicks := movingTicks + 1;
        OpenBarrier();     
      }
      case Closing => {
        // Закриваємо шлагбаум, якщо нічого не заважає
        if newDangerSignal {
          DangerDetected();
        } else {
          ClearDanger();
          movingTicks := movingTicks - 1;
          CloseBarrier();
        }
      }
    }
    
    // Обробка фіксованих режимів
    
    case AlwaysClose => {
      if state == Closing {
        if newDangerSignal {
          DangerDetected();
        } else {
          ClearDanger();
          movingTicks := movingTicks - 1;
          CloseBarrier();
        }
      }
    }

    case AlwaysOpen => {
      if state == Opening {
        movingTicks := movingTicks + 1;
        OpenBarrier();
      }
    }
  }

  // Конструктор: ініціалізація початкового стану
  constructor ()
    ensures Valid()
    ensures !carDetected
    ensures !permissionGranted
    ensures state == Closed
    ensures movingTicks == 0
    ensures openTicks == 0
    ensures permissionTicks == 0
    ensures !dangerDetected
    ensures mode == Normal
  {
    carDetected := false;
    permissionGranted := false;
    openTicks := 0;
    permissionTicks := 0;
    dangerDetected := false;
    mode := Normal;
    state := Closed;
    movingTicks :=0;
  }

  // Встановлення нового режиму роботи
  method SetMode(m: Mode)
  modifies this
  requires Valid()
  ensures dangerDetected == old(dangerDetected)
  ensures carDetected == old(carDetected) 
  ensures movingTicks == old(movingTicks)       
  ensures Valid()                  
{
  if (state == Opening) || (state == Closing) {
    print "It is forbidden to change mode while barrier is moving\n";
  } else 
  if (state==Open && mode==AlwaysOpen && m==Normal) {
    print "Close barrier before changing mode\n";
  } else {
    if (mode != m == Normal){
    permissionTicks := 0;
    }
    mode := m;
    match mode
    case AlwaysClose => {
      permissionGranted := false;
      permissionTicks := 0;
      if state == Open {
        state := Closing; 
      }
    }
    case AlwaysOpen => {
    permissionGranted := false;
    permissionTicks := 0;
      if state == Closed {
      state := Opening;  
      }
    }
    case Normal => {}
  }
  // movingTicks := 0;
}

  // Відкриття шлагбауму
  method OpenBarrier()
    requires (0 <= movingTicks <= MAX_MOVING_TICKS)
    modifies this
    ensures mode == old(mode)       
    ensures dangerDetected == old(dangerDetected)
    ensures carDetected == old(carDetected)                  
    ensures permissionGranted == old(permissionGranted)
    ensures permissionTicks == old(permissionTicks)
    ensures movingTicks == old(movingTicks)
    ensures (old(movingTicks) == MAX_MOVING_TICKS) ==> ((openTicks == 0) && (state == Open))
    ensures !(old(movingTicks) == MAX_MOVING_TICKS) ==> ((openTicks == old(openTicks)) && (state == old(state)))
  {
    
    
    if movingTicks == MAX_MOVING_TICKS {
      openTicks := 0;
      state := Open;
    }
    
  }

  // Закриття шлагбауму
  method CloseBarrier()
    requires (0 <= movingTicks <= MAX_MOVING_TICKS)
    modifies this
    ensures mode == old(mode)
    ensures dangerDetected == old(dangerDetected)
    ensures carDetected == old(carDetected)                  
    ensures permissionGranted == old(permissionGranted)
    ensures permissionTicks == old(permissionTicks)
    ensures movingTicks == old(movingTicks)
    ensures (old(movingTicks) == 0) ==> ((openTicks == 0) && (state == Closed))
    ensures !(old(movingTicks) == 0) ==> ((openTicks == old(openTicks)) && (state == old(state)))
  {
    if movingTicks == 0 {
      openTicks := 0;
      state := Closed;
    }
  }

  // Виявлення автомобіля
  method DetectCar()
    requires !carDetected
    modifies this
    ensures carDetected
    ensures mode == old(mode)
    ensures state == old(state)      
    ensures dangerDetected == old(dangerDetected)               
    ensures permissionGranted == old(permissionGranted)
    ensures openTicks == old(openTicks)
    ensures permissionTicks == old(permissionTicks)
    ensures movingTicks == old(movingTicks)
  {
    carDetected := true;
  }

  // Позначення, що авто покинуло зону
  method CarLeaves()
    requires carDetected
    modifies this
    ensures !carDetected
    ensures mode == old(mode)
    ensures state == old(state)   
    ensures dangerDetected == old(dangerDetected)              
    ensures permissionGranted == old(permissionGranted)
    ensures openTicks == old(openTicks)
    ensures permissionTicks == old(permissionTicks)
    ensures movingTicks == old(movingTicks)
  {
    carDetected := false;
  }

  // Видача дозволу
  method GrantPermission()
    modifies this
    ensures permissionGranted
    ensures mode == old(mode)
    ensures state == old(state)   
    ensures dangerDetected == old(dangerDetected)
    ensures carDetected == old(carDetected)               
    ensures openTicks == old(openTicks)
    ensures permissionTicks == old(permissionTicks)
    ensures movingTicks == old(movingTicks)
  {
    permissionGranted := true;
  }

  // Скасування дозволу
  method RemovePermission()
    requires permissionGranted
    modifies this
    ensures !permissionGranted
    ensures permissionTicks == 0
    ensures mode == old(mode)
    ensures state == old(state)    
    ensures dangerDetected == old(dangerDetected)
    ensures carDetected == old(carDetected)               
    ensures openTicks == old(openTicks)
    ensures movingTicks == old(movingTicks)
  {
    permissionGranted := false;
    permissionTicks := 0;
  }

  // Позначення, що небезпека минула
  method ClearDanger()
    modifies this
    ensures !dangerDetected
    ensures mode == old(mode)
    ensures state == old(state)    
    ensures permissionGranted == old(permissionGranted)
    ensures permissionTicks == old(permissionTicks)
    ensures carDetected == old(carDetected)               
    ensures openTicks == old(openTicks)
    ensures movingTicks == old(movingTicks)
  {
    dangerDetected := false;
  }

  // Виявлення небезпеки
  method DangerDetected()
    modifies this
    ensures dangerDetected
    ensures mode == old(mode)
    ensures state == old(state)    
    ensures permissionGranted == old(permissionGranted)
    ensures permissionTicks == old(permissionTicks)
    ensures carDetected == old(carDetected)               
    ensures openTicks == old(openTicks)
    ensures movingTicks == old(movingTicks)
  {
    dangerDetected := true;
    print "Object detected under barrier, closing stopped\n";
  }
}


// Допоміжний метод для логування стану (для тестування)
method printLog(i: nat, x: Barrier) returns (newI: nat)
{
  print i,") ";
  print x.mode;
  print " ";
  print x.state;
  print " Car: ";
  if x.carDetected {print "T";} else {print "F";}
  print " Permission: ";
  if x.permissionGranted {print "T";} else {print "F";}
  if x.state == Closing {
    print " Safety: ";
    if x.dangerDetected {print "T";} else {print "F";}
  }
  if x.state == Opening || x.state == Closing {
    print " (movingTicks/angle = ", x.movingTicks, ")\n";
  } else {
    print " (permissionTicks = ", x.permissionTicks, " openTicks = ", x.openTicks, ")\n";
  }
  return i + 1;
}

// Головний метод з тестами сценаріїв
method Main() {
  var i :nat := 0;
  var x := new Barrier();
  
  // Тест 1: звичайне використання шлагбаума
  print "\n----------------------------------------\n     Test 1     \n----------------------------------------\n";
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := true,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := true,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := true,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := true,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := true,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);

  // Тест 2.1: встановлення різних режимів
  print "\n----------------------------------------\n     Test 2.1     \n----------------------------------------\n";
  x := new Barrier(); 
  i := 0;
  x.Update(newPermissionSignal := true,  newCarDetectedSignal := true,  newDangerSignal := false);
  i := printLog(i, x);
  
  x.SetMode(AlwaysClose);

  x.Update(newPermissionSignal := false,  newCarDetectedSignal := true,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  
  x.SetMode(AlwaysClose);

  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := true,  newCarDetectedSignal := true,  newDangerSignal := false);
  i := printLog(i, x);

  // Тест 2.2: встановлення різних режимів
  print "\n----------------------------------------\n     Test 2.2     \n----------------------------------------\n";
  x := new Barrier(); 
  i := 0;
  i := printLog(i, x);
  x.SetMode(AlwaysOpen);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  
  x.SetMode(Normal);

  // Тест 3: закриття шлагбаума
  print "\n----------------------------------------\n     Test 3     \n----------------------------------------\n";
  x := new Barrier(); 
  i := 0;
  i := printLog(i, x);
  x.Update(newPermissionSignal := true,  newCarDetectedSignal := true,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := true,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := true,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := true,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newPermissionSignal := false,  newCarDetectedSignal := false,  newDangerSignal := false);
}