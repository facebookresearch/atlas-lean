# Comparison from decidable weak inequalities

Let \(x,y\) be elements of a type with a decidable relation \(\le\). Comparing \(x\) to \(y\) returns *greater* if \(x\le y\) fails, *equal* if both \(x\le y\) and \(y\le x\) hold, and *less* otherwise.

## Sources

- Mathlib, [`cmpLE`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Compare.lean#L31 "cmpLE").
