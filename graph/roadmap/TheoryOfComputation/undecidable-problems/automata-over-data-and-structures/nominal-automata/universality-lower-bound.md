# Universality of nondeterministic nominal automata

There is no algorithm that, given a finite presentation of a nondeterministic nominal automaton $A$
with nonempty orbit-finite alphabet $\Sigma$ over the equality atoms, decides whether $L(A)=\Sigma^*$.
Here $L(A)$ is the set of finite words accepted by $A$; universality requires acceptance of the empty
word as well. The lower bound already holds for non-guessing inputs. It does not require, or promise,
that $A$ is residual.

## Expansion

This is the input lower bound in the reduction of Moerman and Sammartino, who credit Bojańczyk.
For a register-automaton formulation, use the finite-word nonuniversality result, not the result for
infinite words. Demri and Lazić encode accepting runs of a Minsky counter automaton by data words;
the paragraph before Theorem 5.4 identifies the consequence for one-way nondeterministic register
automata. Spell out the effective finite presentation by control locations and register valuations
and match its accepted words to those of the nominal automaton.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Register automata on data words: the universality lower bound](../../../regular-languages/register-automata-on-data-words/register-automata-on-data-words.md)

## Sources

- Joshua Moerman and Matteo Sammartino, [“Residuality and learning for nondeterministic nominal automata”](https://arxiv.org/pdf/1910.11666v7#page=15), *Logical Methods in Computer Science* 18(1):29 (2022), opening of §5, p. 29:15, and the remark after Proposition 5.4, p. 29:18.
- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4), *Logical Methods in Computer Science* 18(2):9 (2022), §1.1 (universality), §3 (configurations and runs), Lemma 3.7 (invariance).
- Stéphane Demri and Ranko Lazić, [“LTL with the freeze quantifier and register automata”](https://arxiv.org/pdf/cs/0610027v3), *ACM Transactions on Computational Logic* 10(3):16 (2009), Theorems 2.7, 2.9(a) and 5.4, finite-word case; numbering of arXiv:cs/0610027v3.
