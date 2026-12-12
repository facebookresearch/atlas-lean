# Target Integral

The sum defining `targetProb` (over the paths of base bits through `S` from the revealed set
 `F`) with each split weight written as a Lebesgue measure: at a node `e` with thresholds `a` (base
 path) and `q` (`target`), the base bit `b` has weight `|I_a(b)| |I_q(target e)|` if `e` is
 resampled independently and `|I_a(b) ∩ I_q(target e)|` otherwise, where
 `I_c(b) = thresholdInterval c b` and `|·|` is Lebesgue measure.
