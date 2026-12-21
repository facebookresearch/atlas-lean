# Relativize Pred

The relativization $\varphi^U$ of an `L`-formula `φ` to the predicate $U$ of the language of
pairs: atomic formulas are unchanged, connectives commute with relativization, and the quantifier
$\forall x\, \psi$ becomes $\forall x\, (U x \to \psi^U)$ (so $\exists x\, \psi$ becomes
$\exists x\, (U x \land \psi^U)$ up to logical equivalence). Source: Ramsey, REU 2010,
Observation 4.4 (which also restricts the free variables of atomic formulas to $U$; the two
versions agree on tuples from $U$).
