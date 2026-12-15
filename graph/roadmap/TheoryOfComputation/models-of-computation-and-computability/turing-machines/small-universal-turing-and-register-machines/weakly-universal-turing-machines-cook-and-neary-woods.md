# Weakly and semi-weakly universal Turing machines via Rule 110 and cyclic tag systems

Allowing periodic infinite tape backgrounds shrinks the universal curve dramatically: weakly universal machines exist in $(7, 2)$, $(4, 3)$, $(3, 4)$, $(2, 5)$ (Cook/Eppstein) and $(6, 2)$, $(3, 3)$, $(2, 4)$ (Neary–Woods), while semi-weakly universal machines exist in $(4, 5)$, $(3, 7)$ (Woods–Neary) and $(5, 4)$, $(7, 3)$ (Watanabe).

**Theorem (Cook; Watanabe; Woods–Neary; Neary–Woods).**

1. *Weakly universal Turing machines via Rule 110 (Cook 2004; Neary–Woods 2009):* Allowing fixed nonempty periodic words $u^\omega$ and $v^\omega$ to the left and right of the finite input encoding, there exist weakly universal single-tape Turing machines simulating the elementary cellular automaton Rule 110 (and hence arbitrary single-tape Turing machines in polynomial time $O(t^4 (\log t)^2)$ via cyclic tag systems) in the state-symbol classes:
   - $(7, 2)$ (Eppstein, published in Cook 2004) and $(4, 3)$, $(3, 4)$, $(2, 5)$ (Cook 2004);
   - improved to $(6, 2)$, $(3, 3)$, and $(2, 4)$ (Neary–Woods 2009).
2. *Semi-weakly universal Turing machines (Watanabe; Woods–Neary 2007):* Restricting the periodic background to only *one* infinite half of the tape (with the other infinite half blank), there exist semi-weakly universal single-tape Turing machines in the symmetric state-symbol pairs:
   - $(4, 5)$ (using $17$ transition rules) and $(3, 7)$ simulating cyclic tag systems in polynomial time $O(t^4 (\log t)^2)$ (Woods–Neary 2007);
   - $(5, 4)$ (using $18$ transition rules) and $(7, 3)$ (plus $(6, 5)$) directly simulating Turing machines in polynomial time $O(t^2)$ (Watanabe 1961, 1972).

**Proof sketch.** Cook proved that Rule 110 simulates arbitrary cyclic tag systems (hence $2$-tag systems and Turing machines) using colliding gliders embedded in the periodic $14$-cell ether background. Neary and Woods encode one spacetime row of Rule 110 directly on a single Turing tape (with the periodic ether initializing both infinite tape ends) and sweep back and forth updating cells according to the Rule 110 local transition table using only $(2, 4)$, $(3, 3)$, or $(6, 2)$ states and symbols. For semi-weak universality, repeating the cyclic-tag production list infinitely often on the left half of the tape eliminates the need to restore marked symbols after reading each appendant.

## Depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)
- [Cyclic tag systems emulate tag systems](../../ram-and-alternative-models/tag-systems/cyclic-tag-systems-emulate-tag-systems.md)
- [Woods–Neary polynomial-time simulation of Turing machines by 2-tag systems](../tag-and-counter-universality/woods-neary-polynomial-time-two-tag-simulation.md)
- [Elementary cellular automata and Wolfram numbers](../../ram-and-alternative-models/cellular-automata/part-01/elementary-cellular-automata-and-wolfram-numbers.md)

## Proof depends on

- [Cyclic tag systems emulate tag systems](../../ram-and-alternative-models/tag-systems/cyclic-tag-systems-emulate-tag-systems.md)
- [Woods–Neary polynomial-time simulation of Turing machines by 2-tag systems](../tag-and-counter-universality/woods-neary-polynomial-time-two-tag-simulation.md)

## Sources

- M. Cook, "Universality in elementary cellular automata", *Complex Systems* 15(1):1–40, 2004, [https://www.complex-systems.com/abstracts/v15_i01_a01/](https://www.complex-systems.com/abstracts/v15_i01_a01/) (Sections 2–4: Rule 110 universality via cyclic tag systems and weakly universal machines).
- T. Neary and D. Woods, "Small weakly universal Turing machines", in *FCT 2009*, LNCS 5699, Springer, 2009, pp. 262–273, [doi:10.1007/978-3-642-03409-1_24](https://doi.org/10.1007/978-3-642-03409-1_24) (Theorems 1–3: weakly universal machines in $(6, 2)$, $(3, 3)$, and $(2, 4)$).
- D. Woods and T. Neary, "Small semi-weakly universal Turing machines", in *MCU 2007*, LNCS 4664, Springer, 2007, pp. 303–315, [doi:10.1007/978-3-540-74593-8_26](https://doi.org/10.1007/978-3-540-74593-8_26) (Theorems 1 and 2: semi-weakly universal machines in $(3, 7)$ and $(4, 5)$ with $17$ transition rules).
- S. Watanabe, "5-symbol 8-state and 5-symbol 6-state universal Turing machines", *Journal of the ACM* 8(4):476–483, 1961, [doi:10.1145/321088.321090](https://doi.org/10.1145/321088.321090), and "4-symbol 5-state universal Turing machine", *Information Processing Society of Japan Magazine* 13(9):588–592, 1972 (semi-weakly universal machines in $(6, 5)$ and $(5, 4)$, and also referencing $(7, 3)$, cf. A. Nozaki, *Kybernetika* 5(1):29–43, 1969 and Woods–Neary 2009, Table 2).
