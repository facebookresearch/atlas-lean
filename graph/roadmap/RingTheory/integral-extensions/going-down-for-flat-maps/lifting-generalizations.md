# Going down means that generalizations lift

Let $f:R\to S$ be a unital homomorphism of commutative rings. Give each prime spectrum its Zariski topology, and write $f^*(Q)=f^{-1}(Q)$ for the induced map from $\operatorname{Spec}(S)$ to $\operatorname{Spec}(R)$. Then $f$ has going down if and only if $f^*$ lifts generalizations: for any point $Q$ upstairs and any generalization $p$ of $f^*(Q)$ downstairs, some generalization of $Q$ maps to $p$. In a prime spectrum the generalizations of a prime are the prime ideals contained in it.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00HW](https://stacks.math.columbia.edu/tag/00HW), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, part (1), for lifting generalizations, not specializations.
- The Stacks Project, *Topology*, [Tag 0063](https://stacks.math.columbia.edu/tag/0063), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, part (2), the meaning of a generalizing map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingDown.lean#L105 "Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap").
