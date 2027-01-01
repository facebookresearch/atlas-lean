# Rewriting one letter power into another is undecidable

An instance consists of a finite alphabet $\Sigma$ with two distinct letters $a,b$ and a finite
system $S$ of rules $\ell\to r$ with $\ell,r\in\Sigma^*$ and $|\ell|=|r|$. A step replaces
$u\ell v$ by $urv$ for a rule of $S$ and arbitrary $u,v\in\Sigma^*$. Write $\Rightarrow_S^*$ for
zero or more such steps.

**Lemma (REWRITE-POWER).** No algorithm decides from this instance whether

$$
\exists n\ge 1,\qquad a^n\Rightarrow_S^* b^n.
$$

The positive integer $n$ is not part of the input.

## Remarks

The source's claims beyond the statement above. Endrullis, Shallit and Smith reduce halting on a
blank tape to this problem (§2, proof of Lemma 1, rules (1)–(7)). Their one-tape machine has a unique
final state and has no next move exactly in that state. The same word of $a$'s can start several
simulations. Each has its own left delimiter and state symbol. Only a simulation that reaches the
final state can turn its tape segment into $b$'s and then replace the delimiter and state symbol
by $bb$.

For the distinction between a supplied input and an empty one, Gajser (§2, Lemma 2.5) gives the
reduction for deterministic machines with one two-way infinite tape: the new machine first writes
the supplied input on its blank tape and then simulates the original machine on that input.

## Depends on

- [Rewriting rules](../../../undecidable-problems/string-rewriting-systems/rule.md)
- [One-step rewriting](../../../undecidable-problems/string-rewriting-systems/step.md)
- [Derivations in a string rewriting system](../../../undecidable-problems/string-rewriting-systems/derives.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- J. Endrullis, J. Shallit and T. Smith, *Undecidability and Finite Automata*, DLT 2017, LNCS 10396.
  Read in [arXiv:1702.01394v2](https://arxiv.org/abs/1702.01394v2): §2, definitions of rewriting and
  REWRITE-POWER, Lemma 1 and its proof.
- D. Gajser, *Verifying Time Complexity of Deterministic Turing Machines*,
  [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), §2, machine models and Lemma 2.5 with its proof;
  published in *Theoretical Computer Science* 600 (2015).
