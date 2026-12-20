# Nonparametric statistics: from ranks and signs to smoothing

Five paired measurements all change in the same direction. Is that enough evidence against a zero median change? Start by sorting observations, decide which rearrangements the null model permits, and then count. At the end, change the question: estimating the height of a density requires a bandwidth, not a count of equally likely signs.

**Prerequisites.** A first course in probability and statistical inference: independence, conditioning, binomial counts, expectations, variance, and the meaning of a p-value and confidence coverage. Basic integration is needed for the last lab. The course uses uncensored real observations; neither a parametric family nor a normal approximation is the starting point.

## 1. Read a sample in two directions

Take the five values $3,1,7,4,2$. The [empirical distribution function](../../glivenko-cantelli-theorem/emp-cdf.md) $F_n(t)$ is the fraction at or below $t$. At $t=3$ it is $3/5$. Read the same staircase in reverse: $F_5(t)$ first reaches $3/5$ at $t=3$, the third [order statistic](../../../hypothesis-testing/split-conformal-prediction/order-statistic.md). In general, for $1\le k\le n$, $X_{(k)}\le t$ exactly when $F_n(t)\ge k/n$. A value repeated twice makes one jump of size $2/n$, not two jumps at different locations.

**Check.** Replace $4$ by $3$ and sketch the steps. The jump at $3$ is now $2/5$ and $F_5(3)=4/5$, but the third order statistic is still $3$. This is a description of a sample; the [Glivenko–Cantelli theorem](../../glivenko-cantelli-theorem/glivenko-cantelli.md) makes a different assertion: for IID observations the largest discrepancy between $F_n$ and the population CDF tends to zero almost surely as $n$ grows.

## 2. Which labels are exchangeable?

Suppose two groups of size two are sampled independently, with IID observations within each group. Under the null all four have the same continuous distribution. Pool and sort the four observations. Given the sorted values, each choice of two ranks for group A is equally likely: the joint law does not change when observation labels are permuted. This is the [uniform rank law](../sample-rank-uniform-of-nonatomic.md) together with [independence of ranks and sorted values](../rank-indep-of-sorted.md). The [rank sum](../kruskal-wallis/rank-sum.md) adds the two ranks assigned to A. The six choices give sums $3,4,5,5,6,7$. If A holds the two largest ranks, the *upper*-tail p-value is $1/6$, not $1/5$: count assignments, not distinct statistic values.

This is exact at four observations and does not depend on the shape of the common distribution. Equal medians alone do not make the two groups exchangeable. In a randomized experiment it is the actual assignment design, not a common-population assumption, that supplies the reference probabilities under a sharp null. See [validity of permutation p-values](../../../hypothesis-testing/rank-and-permutation-tests/permutation-tests/is-valid-pvalue-permutation-pvalue.md). Before shuffling, name the units, the null, and the allowed shuffles.

## 3. Capstone: five paired differences

Suppose the five values above are after-minus-before differences, one per independently sampled pair. The two measurements *inside* a pair need not be independent. Assume the differences are IID and have a continuous distribution; the null says that zero is a [median of the differences](../../../distributions/distribution-functions/median-of-a-distribution/is-median.md), not that the two marginal means agree. Count positive differences using the following result.

- [Exact two-sided sign test for a median](two-sided-sign-test.md)

Continuity gives no mass at zero, so under the null each sign is positive with probability $1/2$. Independence across pairs gives each of the $2^5=32$ sign strings probability $1/32$. The observed positive count is $S=5$. The only counts at least as far from $5/2$ are $0$ and $5$, one string each. Thus the two-sided p-value is $2/32=1/16=0.0625$. A positive-direction alternative specified in advance would give $1/32$; choosing that tail after seeing the data is not the two-sided test. Even unanimity does not reject at the 5% level here.

**An interval from the same count.** Now let $m$ be any fixed population median, not necessarily zero. The closed interval from the smallest to the largest difference misses $m$ exactly when all five observations fall strictly on one side. Its repeated-sample coverage is $1-2/32=15/16$, or 93.75%. Here the observed interval is $[1,7]$. It excludes zero at its own confidence level; it is not a 95% interval. Coverage is a property of the sampling procedure, not a posterior probability assigned to this particular interval.

**What breaks?** Three superficially similar changes require different answers:

- A recorded zero is not a plus or a minus. If the observations are IID and the nonzero signs are conditionally balanced, discarding zeros and conditioning on the number left gives a fair binomial count of that size. With an atom at zero, median zero alone does not give that balance: masses $0.1,0.5,0.4$ at $-1,0,1$ make four fifths of the nonzero signs positive. Consider how zeros arose, including rounding, before using the conditional test. If no nonzero differences remain, there is no directional evidence.
- Equal *nonzero* magnitudes do not change the sign count. They do affect the ranks used by the [Wilcoxon signed-rank statistic](../wilcoxon-signed-rank/signed-rank-statistic.md), which weights each positive sign by its absolute difference's rank. Its [usual exact reference law](../wilcoxon-signed-rank/measure-real-signed-rank-statistic-eq.md) assumes independent, atomless differences symmetric about zero. A median alone does not make signs fair **conditional on magnitudes**. With tied magnitudes one must specify ranks (for example, midranks) and calibrate for those ranks rather than use a tie-free table.
- If all five differences equal one common continuous draw with median zero, the five signs are either all positive or all negative with total probability **one**. The marginal signs are fair, but $32$ equally likely strings are the wrong reference set. Identify the independent units or use the randomizations the design actually permits; do not count repeated observations as independent pairs.

## 4. Smoothing lab: bandwidth changes the question

A sign test discards distances. A [kernel density estimate](../../kernel-bias/kernel-density-estimation/kde.md) uses them: it averages a bump of width controlled by $h>0$ around each observation. Here is a separate sampling model with a known answer so that bias can be measured. Draw $n\ge1$ IID values from the triangular density $f(x)=1-|x|$ on $[-1,1]$, zero elsewhere. Estimate the peak $f(0)=1$ using a uniform kernel. With $0<h\le1$, the estimate is $N_h/(2nh)$, where $N_h$ counts observations in $[-h,h]$.

The window probability is $p_h=2\int_0^h(1-x)\,dx=2h-h^2$. Thus $N_h$ is binomial with parameters $n,p_h$. The expected height is $p_h/(2h)=1-h/2$, and its variance is $p_h(1-p_h)/(4nh^2)$. Compare at the **same** sample size:

| Half-width $h$ | Probability in window | Expected height | Bias at the peak | Variance |
| --- | --- | --- | --- | --- |
| $1/4$ | $7/16$ | $7/8$ | $-1/8$ | $63/(64n)$ |
| $1/2$ | $3/4$ | $3/4$ | $-1/4$ | $3/(16n)$ |

The wider window averages in more of the lower slopes: the peak estimate varies less across samples but undershoots by more. These numbers depend on the triangular density. One curve from one dataset cannot reveal its own sampling bias or variance. For the general [pointwise mean-square consistency result](../../kernel-bias/kernel-density-estimation/kde-mse-tends-to-zero.md), identify the bounded density continuous at the evaluation point, the integrable unit-mass, square-integrable kernel, independent sampling, and bandwidths with $h_n\to0$ but $nh_n\to\infty$. A fixed bandwidth leaves bias at this peak; shrinking the window too fast leaves it noisy. Consistency is a limit statement, not an exact finite-sample p-value or confidence band for the density.

## Sources and course level

- **Course scope:** SMU [STAT 4385, *Nonparametric Statistics*](https://bpb-us-w2.wpmucdn.com/people.smu.edu/dist/5/1557/files/2025/12/Fall-2024-STAT-4385-001-Nonparametric-Statistics.pdf), “Course Description” and “Student Learning Outcomes” (ranks, one- and multisample procedures, permutation tests); Carnegie Mellon [36-402, *Undergraduate Advanced Data Analysis*](https://www.stat.cmu.edu/~cshalizi/uADA/13/), “Smoothing” (kernel density estimation).
- **Empirical distributions and smoothing:** C. Shalizi, [“Estimating Distributions and Densities,” §§15.2, 15.4–15.4.1](https://www.stat.cmu.edu/~cshalizi/uADA/13/lectures/ch15.pdf), empirical CDF (15.1), kernel estimate (15.19), its expectation and variance. The triangular peak is a worked example using those definitions.
- **Exchangeability:** Stanford STATS 200, [Lecture 9, §§9.1–9.2](https://web.stanford.edu/class/stats200/Lecture09.pdf), pooled ranks, the rank-sum null and permutation tests.
- **Paired inference:** Penn State STAT 500, [Lesson 11, “Inference for the Population Median” and “The Sign Test”](https://online.stat.psu.edu/stat500/Lesson11); C. Geyer, [*Nonparametric Tests and Confidence Intervals*, §§1.1–1.3 and 2](https://www.stat.umn.edu/geyer/old03/5102/notes/rank.pdf), sign counting, interval inversion, and the stronger signed-rank assumptions.

- [Positive Count](positive-count.md)

- [Two Sided PValue](two-sided-pvalue.md)
