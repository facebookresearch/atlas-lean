# Length Scale

Length scale `a = √(K / (π G)) ρc^(-1/3)` of an index-three polytrope with pressure
coefficient `K`, Newton's constant `G` and central density `ρc`. The physical domain is
`0 < K`, `0 < G`, `0 < ρc`, where `a > 0` (`lengthScale_pos`). Elsewhere the value comes
from Mathlib's totalized `Real.sqrt` (zero on negative arguments) and real power, and has
no physical meaning.
