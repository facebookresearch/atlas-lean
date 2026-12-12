# Causal Abs Jump

The absolute jump at step `t`: the sum over all triples `(base, left, right)` of
 `|T.evalR right - T.evalR left|` times `tripleJointProb μ ∅ base left right` along the triple
 order `extendDecisionTreeTriple (some t) T base univ`.
