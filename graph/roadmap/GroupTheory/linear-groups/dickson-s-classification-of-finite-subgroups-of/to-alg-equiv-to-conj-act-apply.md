# Conjugation as an algebra automorphism

For $g \in \mathrm{GL}_2(F)$, Mathlib's algebra
automorphism `MulSemiringAction.toAlgEquiv F (Matrix (Fin 2) (Fin 2) F) (ConjAct.toConjAct g)` of
$M_2(F)$ is $m \mapsto g m g^{-1}$.
