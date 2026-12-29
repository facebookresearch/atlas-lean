# BDD encoding of a finite Kripke structure

Let $M = (T, I, L)$ be a [Kripke structure](../../temporal-specification/kripke-structures-with-initial-states.md) over a finite set $S$ of states and a set $AP$ of atomic propositions, with transition relation $T \subseteq S \times S$, initial state set $I \subseteq S$ and labelling $L : S \to \mathcal{P}(AP)$. Neither finiteness of $AP$, nonemptiness of $S$ or $I$, nor totality of $T$ is required by the encoding.

Fix a bit-width $n \in \mathbb{N}$, an injective function $\mathrm{enc} : S \to \{0, 1\}^n$ encoding states as $n$-bit vectors (when $n = 0$, $\{0, 1\}^0$ consists of the single empty bit vector), and two disjoint lists $\bar v = (v_1, \dots, v_n)$ and $\bar v' = (v'_1, \dots, v'_n)$ of $n$ natural-number variables (current-state and next-state variables) whose $2n$ entries are pairwise distinct. Identifying $\mathrm{false}$ with $0$ and $\mathrm{true}$ with $1$, write $\sigma(\bar v) = (\sigma(v_1), \dots, \sigma(v_n)) \in \{0, 1\}^n$ and $\sigma(\bar v') = (\sigma(v'_1), \dots, \sigma(v'_n)) \in \{0, 1\}^n$ for any assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$.

A [reduced ordered binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDD) $B$ *represents a subset* $A \subseteq S$ (with respect to $\mathrm{enc}$ and $\bar v$) if its [evaluation](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eval.md) $B.\mathrm{eval}$ depends only on $\{v_1, \dots, v_n\}$ and, for every assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$,

$$
B.\mathrm{eval}\,\sigma = \mathrm{true} \iff \exists s \in A,\ \sigma(\bar v) = \mathrm{enc}(s).
$$

In particular, $B.\mathrm{eval}\,\sigma = \mathrm{false}$ whenever $\sigma(\bar v) \notin \mathrm{enc}(S)$.

A *BDD encoding* of $M$ (with respect to $\mathrm{enc}, \bar v, \bar v'$) consists of:

1. an ROBDD $B_S$ representing the set $S$ of all encoded states;
2. an ROBDD $R$ whose evaluation depends only on $\{v_1, \dots, v_n, v'_1, \dots, v'_n\}$ such that, for every assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$,

    $$
    R.\mathrm{eval}\,\sigma = \mathrm{true} \iff \exists s, t \in S,\ (s, t) \in T \wedge \sigma(\bar v) = \mathrm{enc}(s) \wedge \sigma(\bar v') = \mathrm{enc}(t);
    $$

3. for each atomic proposition $a \in AP$, an ROBDD $B_a$ representing $\{s \in S \mid a \in L(s)\}$.

## Remarks

The source's claims beyond the statement above. Katoen (Lecture 18, slides 7/47-8/47) chooses $n \ge \lceil \log_2 |S| \rceil$ for a nonempty finite transition system, describes bit vectors in $\{0, 1\}^n \setminus \mathrm{enc}(S)$ as unreachable pseudo-states, and represents sets of states and the transition relation by characteristic switching functions $\chi_T : \{0, 1\}^n \to \{0, 1\}$ and $\Delta : \{0, 1\}^{2n} \to \{0, 1\}$. Katoen (Lecture 19, slides 20/40 and 28/40) describes placing each next-state variable immediately after its current-state counterpart ($v_1 < v'_1 < \dots < v_n < v'_n$) as a common practice when encoding transitions, and notes that a single shared OBDD can store $R$, the atomic-proposition sets and the satisfaction sets of all subformulas.

## Depends on

- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)
- [Evaluation of a binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eval.md)
- [Reduced ordered binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md)

## Proof depends on

None.

## Sources

- J.-P. Katoen, *Model Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf>, slides 7/47-8/47 (injective bit-vector encoding, pseudo-states, characteristic functions $\chi_T$ and $\Delta$).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slides 20/40 (interleaved variable ordering) and 28/40 (shared OBDDs for CTL model checking).
