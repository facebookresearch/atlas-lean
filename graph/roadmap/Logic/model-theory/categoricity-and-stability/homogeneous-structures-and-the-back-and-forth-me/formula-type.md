# Formula Type

The type of the tuple `a`: the set of formulas it satisfies. Unlike Mathlib's
`FirstOrder.Language.Theory.typeOf`, a complete type of a fixed theory, it compares tuples in
arbitrary structures: `formulaType a = formulaType b` is `SameType a b`, and
`sameType_iff_typeOf_eq` relates the two notions in models of a theory.
