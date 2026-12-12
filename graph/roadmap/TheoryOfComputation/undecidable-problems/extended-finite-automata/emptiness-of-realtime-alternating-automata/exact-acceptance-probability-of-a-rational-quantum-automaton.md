# Attaining a given acceptance probability is undecidable for rational quantum automata

For a [quantum finite automaton](quantum-finite-automata.md) $M$, write $f_M(w)$ for the probability with which
$M$ accepts the word $w$.

**Theorem.** Fix the amplitudes to be rational: no algorithm decides, given such a quantum
finite automaton $M$ and a number $p \in [0,1]$, whether there is a word $w$ with $f_M(w) =
p$. The question is already undecidable for measure-once (Moore–Crutchfield) quantum finite
automata.

The source states this result where it needs it, for the emptiness problem of universal
quantum automata, and credits it to Derksen, Jeandel and Koiran and to Blondel, Jeandel,
Koiran and Portier, noting that it holds already for the measure-once model of Moore and
Crutchfield.

## Depends on

- [Quantum finite automata](quantum-finite-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The source reports the result rather than proving it, citing the work of Derksen, Jeandel and
Koiran and of Blondel, Jeandel, Koiran and Portier.

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): the paragraph before Corollary 4.2 in Section 4, where the result is stated with its
  attributions.
