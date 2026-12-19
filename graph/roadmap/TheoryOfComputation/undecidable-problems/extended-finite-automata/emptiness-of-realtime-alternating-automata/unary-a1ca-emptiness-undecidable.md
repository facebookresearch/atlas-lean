# Undecidability of emptiness for unary realtime alternating one-counter automata

No algorithm, given the finite description of a realtime alternating
one-counter automaton $A$ over $\{u\}$, decides whether $A$ accepts some word
$u^m$ with $m\geq 0$. The empty word ($m=0$) is among the inputs. Equivalently,
there is no algorithm deciding whether the language of $A$ is empty.

## Proof sketch

The reduction takes a deterministic machine on empty input to a unary
automaton whose language is nonempty exactly when the machine halts. A
decision procedure for the unary automata would therefore decide blank-input
halting.

## Depends on

- [Realtime alternating one-counter automata](realtime-alternating-one-counter-automata.md)
- [Acceptance by a realtime A1CA](a1ca-accepts.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Passing from general halting to blank-input halting at the left end](blank-input-halting-transfer.md)
- [A unary clock for blank-input halting](unary-clock-halting-simulation.md)

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, “Alternating, private alternating, and quantum alternating realtime automata,” *Logical Methods in Computer Science* 15(3):22 (2019), Theorem 2.1 and its proof, pp. 22:3–22:4 ([published article](<https://doi.org/10.23638/LMCS-15(3:22)2019>); [arXiv:1407.0334v5](https://arxiv.org/abs/1407.0334v5)).
