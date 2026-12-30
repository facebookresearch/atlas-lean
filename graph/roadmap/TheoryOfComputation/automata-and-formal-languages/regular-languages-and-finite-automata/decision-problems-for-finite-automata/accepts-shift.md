# Acceptance of a shift by a padding letter is undecidable

Let $\Gamma$ be a finite alphabet and $c$ a letter outside it. For words $s$ and $t$ of the same
length, $s\times t$ pairs their letters position by position. A finite automaton $M$ over
$(\Gamma\cup\{c\})^2$ is given as an [encoded NFA](../../../decision-procedures/encoded-finite-automata/encoded-nfa.md)
with accepted language $L(M)$.

**Theorem (ACCEPTS-SHIFT).** No algorithm decides, given $\Gamma$, $c$ and $M$, whether

$$
(xc^n)\times(c^n x)\in L(M)\qquad\text{for some }x\in\Gamma^*\text{ and integer }n\ge 0.
$$

The word $x$ may be empty. For $n=0$ the two components are both $x$.

## Remarks

The source's claims beyond the statement above. Requiring $n\ge |x|$ instead gives a problem solvable
in cubic time (§3, Remark 3 and Theorem 4; the construction starts with a deterministic automaton).
The proof of Theorem 5 (§4) uses the same [encoding of derivations](rewrite-power-shift-language.md)
for the problem of [detecting powers of the base](whether-a-k-automatic-set-of-rationals-contains.md).

## Depends on

- [Encoded NFA](../../../decision-procedures/encoded-finite-automata/encoded-nfa.md)
- [Language of an encoded NFA](../../../decision-procedures/encoded-finite-automata/language-2.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Rewriting one letter power into another is undecidable](rewrite-power.md)
- [A regular language encoding derivations by a shift](rewrite-power-shift-language.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- J. Endrullis, J. Shallit and T. Smith, *Undecidability and Finite Automata*, DLT 2017, LNCS 10396.
  Read in [arXiv:1702.01394v2](https://arxiv.org/abs/1702.01394v2): §3, definition of the product of words,
  Theorem 2 and its proof, Remark 3 and Theorem 4; §4, proof of Theorem 5.
