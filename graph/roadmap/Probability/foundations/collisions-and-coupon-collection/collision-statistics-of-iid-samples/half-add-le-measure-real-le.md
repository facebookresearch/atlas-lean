# Probability that one of two i.i.d. variables is at least the other

Let `(Ω, P)` be
a probability space, `w : ℕ`, and `X Y : Ω → Fin w` random variables with values in
`{0, …, w - 1}` that are independent (`IndepFun X Y P`) and identically distributed
(`IdentDistrib X Y P P`, which includes almost-everywhere measurability of `X` and `Y`). Then

`1/2 + 1/(2w) ≤ P[Y ≤ X]`,

where `P[Y ≤ X]` is the real-valued probability `P.real {ω | Y ω ≤ X ω}` of the event `X ≥ Y`.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", *Bioinformatics* 34(13) (2018) i13–i22, Section 3.3, Lemma 2. https://doi.org/10.1093/bioinformatics/bty258
