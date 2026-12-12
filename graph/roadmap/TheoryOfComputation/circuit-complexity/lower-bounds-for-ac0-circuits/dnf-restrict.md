# Restriction of a DNF formula by a literal

Given a literal `l = (x, b)`, drop every
term containing the opposite literal `(x, !b)` (falsified by setting `x` to `b`) and erase
the variable `x` from every remaining term. This is dual to `Cslib.Logic.LegacyPL.CNF.restrict`.
