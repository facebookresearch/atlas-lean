# Enc Tuple

An encoded tuple letter: a list of `(isLetter, value)` pairs, whose entry
`j` encodes the component of variable `j` (`(true, a)` is the letter `a`,
`(false, _)` is padding). It may have any length; `WellFormed` requires one
entry per variable for each terminal tuple of a grammar.
