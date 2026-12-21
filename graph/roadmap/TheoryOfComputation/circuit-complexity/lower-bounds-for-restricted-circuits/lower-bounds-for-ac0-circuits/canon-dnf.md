# Canonical decision tree of a DNF

**Canonical decision tree of a DNF**, dual to `canonCNF`: a leaf `true` if some term is
empty, a leaf `false` if no term remains; otherwise query, in order, all variables of the
first term, restrict the formula by the answers and recurse.
