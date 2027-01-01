# MKTP is hard on average for AC0[p]

For every prime $p$, no polynomial-size $\mathrm{AC}^0[p]$ circuit family solves MKTP on average, even with zero-sided error on all but an $\varepsilon$ fraction of inputs, for any constant $\varepsilon\in(0,1)$. This strengthens earlier worst-case $\mathrm{AC}^0[p]$ lower bounds for MKTP.

**Theorem (Hirahara–Santhanam).** There is a threshold function $s(n)$ such that $\mathrm{MKTP}[s]$ is not in $\mathrm{AC}^0[p]$ on average with error $\varepsilon$, for every prime $p$ and every constant $\varepsilon\in(0,1)$. Here an $\mathrm{AC}^0[p]$ circuit computes a language on average with error $\varepsilon$ if, on each input length, it outputs the correct answer or "?" on every input and outputs "?" on at most an $\varepsilon$ fraction of inputs under the uniform distribution. In the case $p\ne2$ the proof takes $s(n)=n-\sqrt{n}$.

## Expansion

For odd $p$, use the parity-block generator with $k=n^3$ and output length $N=nk+k$. The KT bound is below $N-\sqrt N$ for all sufficiently large $n$, while counting KT descriptions shows that at most a $2^{-\sqrt N}$ fraction of uniform strings meet the threshold. Treating abstention as acceptance therefore accepts every generator output and gives an acceptance gap of at least $1-\varepsilon-2^{-\sqrt N}$ over uniform strings.

The remaining odd-prime step is the Fefferman–Shaltiel–Umans–Viola resampling reduction summarized in Lemma 32: obtain a predictor for parity from a constant-gap distinguisher, then use resampling and approximate majority to compute parity exactly at every input with a constant-depth oracle circuit. Substituting an $\mathrm{AC}^0[p]$ distinguisher for the oracle gates gives an $\mathrm{AC}^0[p]$ circuit for parity, contrary to the linked Smolensky lower bound.

For $p=2$, the remaining steps are to specify the connectivity matrix determinant (CMD) generator and its parameters, establish the $nk+n^{O(1)}$ KT bound of Fact 35, and use the resulting gap between the generator outputs and typical uniform strings to turn an abstaining MKTP solver into a constant-gap distinguisher. Lemma 36 also requires the CMD resampling reduction to exact computation with distinguisher-oracle gates and the reduction from majority to CMD. Substituting the $\mathrm{AC}^0[2]$ distinguisher then gives an $\mathrm{AC}^0[2]$ circuit for majority, contrary to the linked Razborov lower bound.

## Depends on

- [KT complexity and the minimum KT problem MKTP](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)
- [AC0(m): constant-depth circuits with MOD gates](../../../complexity-classes/time-and-space-complexity-classes/ac0-mod.md)

## Proof depends on


- [Razborov: majority is not in AC0(2)](../../lower-bounds-for-restricted-circuits/razborov-majority-not-in-ac0-mod-two.md)
- [Smolensky's theorem: MOD_q is not in AC0(p)](../../lower-bounds-for-restricted-circuits/constant-depth-circuit-lower-bounds/smolensky-s-theorem-mod-q-is-not-in-ac0-p.md)
- [The parity-block generator](parity-block-generator.md)
- [KT bound for parity-block generator outputs](parity-block-generator-kt-bound.md)
- [An abstaining MKTP solver distinguishes parity-block outputs](mktp-distinguishes-parity-generator.md)

## Sources

- Shuichi Hirahara, Rahul Santhanam, "On the Average-Case Complexity of MCSP and Its Variants", *Computational Complexity Conference (CCC)*, 2017, https://doi.org/10.4230/LIPIcs.CCC.2017.7 (Theorem 30, Definition 31, Lemma 32, Claims 33 and 34, Fact 35, Lemma 36).
