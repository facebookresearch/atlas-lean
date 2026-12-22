# Next-free LTL formulas

An LTL formula is *next-free* when it is built from atoms and
truth using only negation, conjunction and until; in particular it contains no `next` operator.
Since `eventually`, `always` and `release` unfold to `until`, `not` and `top`, formulas built
with them qualify automatically when their parts do.
