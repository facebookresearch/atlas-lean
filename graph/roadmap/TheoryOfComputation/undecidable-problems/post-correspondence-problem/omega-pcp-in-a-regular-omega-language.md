# The infinite Post correspondence problem in a regular ω-language

An instance of the *infinite Post correspondence problem in a regular ω-language*, written $\omega$-PCP(Reg), is a pair of
$n$-tuples of nonempty words together with a Büchi automaton over the index alphabet $\{1, \dots, n\}$; a solution is an
infinite index sequence that the automaton accepts and on which the two tuples spell the same infinite word.

Precisely, an instance consists of an integer $n \ge 1$, a finite alphabet $\Gamma$, two $n$-tuples $(x_1, \dots, x_n)$
and $(y_1, \dots, y_n)$ of nonempty words over $\Gamma$, and a Büchi automaton $\mathcal{A} = (K, \{1, \dots, n\}, \delta, q_0, F)$
with a finite set $K$ of states, an initial state $q_0 \in K$, a set $F \subseteq K$ of accepting states and a transition
map $\delta$ from $K \times \{1, \dots, n\}$ to the subsets of $K$. The automaton accepts an infinite word over
$\{1, \dots, n\}$ when it has a run on that word starting in $q_0$ that is in $F$ infinitely often (the
[Büchi acceptance condition](../../omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)), and
$L(\mathcal{A})$ is the set of infinite words it accepts. A *solution* of the instance is an infinite word
$i_1 i_2 i_3 \cdots \in L(\mathcal{A})$ such that

$$
x_{i_1} x_{i_2} x_{i_3} \cdots = y_{i_1} y_{i_2} y_{i_3} \cdots ,
$$

an equality of infinite words over $\Gamma$; both sides are infinite because every $x_i$ and every $y_i$ is nonempty.

Büchi automata are numbered by a computable injective indexing, and each instance, its alphabet $\Gamma$ included, is
likewise coded by an index $\bar I \in \mathbb{N}$. The *set of solvable instances* is the set of indices of the
instances that have at least one solution. The alphabet is thus part of the instance and may be any finite alphabet: the
source fixes none for the problem, and its applications start from an instance over an arbitrary alphabet $\Gamma$.

In the source, $\omega$-PCP(Reg) arises from the infinite Post correspondence problem on the same tuples of nonempty
words by admitting only solutions in $L(\mathcal{A})$; for that problem in the formulation by morphisms, see
[the infinite Post correspondence problem](the-infinite-post-correspondence-problem.md).

## Depends on

- [Büchi acceptance condition](../../omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

None.

## Sources

- O. Finkel, "Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language", *International Journal of Foundations of Computer Science* 23(7):1481–1497, 2012, doi:[10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606) (not read; unverified); read in arXiv:1107.5886v1: Section 3, the definition of $\omega$-PCP(Reg), its solutions and the indices of automata and instances (p. 7), the instances over an arbitrary alphabet $\Gamma$ in the proofs of Theorems 4.2, 4.6 and 4.9 (pp. 10, 14 and 17), and Definition 2.1, Büchi automata and the ω-languages they accept (p. 4).
