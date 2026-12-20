# Comparison from decidable weak inequalities

Let \(x,y\) be elements of a type with a decidable relation \(\le\). Comparing \(x\) to \(y\) returns *greater* if \(x\le y\) fails, *equal* if both \(x\le y\) and \(y\le x\) hold, and *less* otherwise.

## Idea

Without totality the greater tag need not mean that the reverse weak comparison holds: the first failed test alone selects it.

## Statements

- [Comparison from decidable weak inequalities (`cmpLE`)](comparison-from-decidable-weak-inequalities.md).
