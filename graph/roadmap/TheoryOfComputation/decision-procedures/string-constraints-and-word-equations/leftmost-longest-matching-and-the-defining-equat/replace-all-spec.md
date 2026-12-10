# Defining equations of leftmost-longest replaceAll

For a candidate function `f`
taking the subject, the pattern and the replacement, the conjunction of the four equations
defining `replaceAll` by induction on the length `|u|` of the subject `u`: if `u` has no
factor in `L(e)` then `f u e v = u`; if `ε ∈ L(e)` and `u` itself is the leftmost and
longest matching of `e` in `u` then `f u e v = v`; if `ε ∈ L(e)`, `u = u₁ ++ [a] ++ u₂`
with `a ∈ Σ`, and `u₁` is the leftmost and longest matching of `e` in `u`, then
`f u e v = v ++ [a] ++ f u₂ e v`; if `ε ∉ L(e)`, `u = u₁ ++ u₂ ++ u₃`, and `u₂` is the
leftmost and longest matching of `e` in `u`, then `f u e v = u₁ ++ v ++ f u₃ e v`.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", POPL 2018, Definition 3.3.
