# Timed synthesis is decidable for a fixed clock bound

For each fixed integer $k\ge 0$, there is an algorithm for the following decision problem. Given finite action alphabets $A,B$ and a nondeterministic timed Büchi automaton with possible silent transitions specifying Player I's winning set $W$, does Player II have a winning $(k,m)$-controller for some nonnegative integer $m$? Only the number of controller clocks is bounded in advance. The bound does not apply to the automaton for $W$.

## Depends on

- [Region controllers for timed synthesis](region-controllers-for-timed-synthesis.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Büchi–Landweber theorem](../../muller-rabin-and-streett-games/buchi-landweber-theorem.md): the untimed synthesis problem at the end of the reduction.

## Expansion

Construct the auxiliary game for a fixed pair $(k,m)$ and prove both directions of the correspondence between its winning untimed controllers and winning $(k,m)$-controllers in the original game. Then construct a single auxiliary game depending on $k$ but not on $m$. Prove that it has a winning untimed controller exactly when one of the games indexed by $m$ does. In particular, extract a finite bound from a winning controller in the single game. Testing successive values of $m$ alone would not decide negative instances. Give the effective reduction to a finite untimed game before applying Büchi–Landweber.

## Related results

- [Determinizability and complementability of timed automata are undecidable](../decision-problems-for-timed-languages/determinizability-and-complementability-of-timed.md): the contrasting undecidability of exact deterministic recognition with unrestricted resources.

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, [*Timed Games and Deterministic Separability*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol168-icalp2020/LIPIcs.ICALP.2020.121/LIPIcs.ICALP.2020.121.pdf), ICALP 2020, LIPIcs 168, Theorems 1.2–1.3, p. 121:3, §3, p. 121:6, Lemma 3.1, and §5, pp. 121:8–13, especially Lemmas 5.2–5.3 for the fixed pair, §5.2, equation (11) and Lemma 5.4, p. 121:12, and the proof of Theorem 1.3 on p. 121:13.
