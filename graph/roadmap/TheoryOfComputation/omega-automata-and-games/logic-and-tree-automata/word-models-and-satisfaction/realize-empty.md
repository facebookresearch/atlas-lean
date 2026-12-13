# Satisfaction in the empty word structure

Evaluate an MSO formula in
the empty word structure, mirroring `Formula.realize` over the empty carrier:
atomic formulas that typecheck without model data (`eq`, `mem`) are unchanged,
while `lt` and `pred` consult the absent order and letter predicates and so
never hold; universal position quantification is vacuous and set quantifiers
range over subsets of the empty carrier.
