datatype State = Closed | Open

// Клас моделі шлагбауму для формальної верифікації
class Barrier {
  var state: State                // Поточний стан
  var dangerDetected: bool        // Чи не нічого не заважає під шлагбаумом (використовується тільки під час закриття)
  var needOpen: bool              // Чи потрібно відкривати шлагбаум (наприклад, якщо виявлено автомобіль перед шлагбаумом)

  // Предикат валідності стану: визначає інваріанти для кожного режиму
  predicate Valid()
    reads this
  {

        match state 
          // Якщо шлагбаум відкритий, то
          case Open => (

            // Шлагбаум залишається відкритим за потреби
            needOpen

            // АБО

            // Шлагбаум не закривається, поки щось знаходиться під ним
            || dangerDetected

          )
          // Якщо шлагбаум закритий, то
          case Closed => (

            // Шлагбаум залишається закритим за відсутності потреби
            !needOpen

          )
      
  }

  method Update(
    newOpenSignal: bool,  // Сигнал про виявлення авто перед шлагбаумом 
    newDangerSignal: bool        // Сигнал про присутність предметів, що можуть заважати закриттю шлагбаума
    )
    requires Valid()
    modifies this
    ensures Valid()
  {

    match state
      case Open => {

        // Оновлення станів
        if newOpenSignal != needOpen {
          needOpen := newOpenSignal;
        }
        if newDangerSignal != dangerDetected {
          dangerDetected := newDangerSignal;
        }

        // Закриття шлагбаума
        if (!needOpen&&!dangerDetected) {      
          state := Closed;
        }
      }
      case Closed => {

        // Оновлення станів
        if newOpenSignal != needOpen {
          needOpen := newOpenSignal;
        }
        if newDangerSignal != dangerDetected {
          dangerDetected := newDangerSignal;
        }
        
        // Відкриття шлагбаума
        if needOpen {     
          state := Open;
        }

    }

  }
    


  // Конструктор: ініціалізація початкового стану
  constructor ()
    ensures Valid()
    ensures !needOpen
    ensures state == Closed
    ensures !dangerDetected
  {
    needOpen := false;
    dangerDetected := false;
    state := Closed;
  }

}


// Допоміжний метод для логування стану (для тестування)
method printLog(i: nat, x: Barrier) returns (newI: nat)
{
  print i,") ";
  print x.state;
  print "\n";
  print "   needOpen: ";
  if x.needOpen {print "T";} else {print "F";}
  print ",   dangerDetected: ";
  if x.dangerDetected {print "T";} else {print "F";}
  print "\n";
  return i + 1;
}

// Головний метод з тестами сценаріїв
method Main() {
  var i :nat := 0;
  var x := new Barrier();
  
  // Тест 1: звичайне використання шлагбаума
  print "\n----------------------------------------\n     Test     \n----------------------------------------\n";
  i := printLog(i, x);
  x.Update(newOpenSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newOpenSignal := true,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newOpenSignal := true,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newOpenSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newOpenSignal := true,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newOpenSignal := true,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newOpenSignal := false,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newOpenSignal := false,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newOpenSignal := false,  newDangerSignal := false);
  i := printLog(i, x);
  x.Update(newOpenSignal := false,  newDangerSignal := true);
  i := printLog(i, x);
  x.Update(newOpenSignal := false,  newDangerSignal := true);
  i := printLog(i, x);

}