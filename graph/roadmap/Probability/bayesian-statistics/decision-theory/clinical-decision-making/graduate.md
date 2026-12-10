# Clinical decision making: policies, experiments and the price of a signal

What can a decision maker do with a signal that could not be done before? Distinguish increasing the set of possible policies from increasing the price paid to use them. The former cannot hurt an optimizer; the latter can. The action labels, observation laws and preferences below are hypothetical.

**Entry:** Bayesian inference and optimization on finite sets. From the [undergraduate route](undergraduate.md), be able to reconstruct the joint table, handle an empty observation branch, derive the $1/3$ threshold including ties, and evaluate a contingent action tree. **Exit:** derive the finite-signal inequality, compare experiments by simulating one from another, price an optional observation, and solve a finite sequential extension without predicting a clinical outcome.

**Route:** policy space → information bounds → randomized coarsening → price and sensitivity → sequential capstone → empirical translation. [MIT HST.950J’s syllabus](https://ocw.mit.edu/courses/hst-950j-biomedical-computing-fall-2010/pages/syllabus/) and [UC Berkeley STAT 210A, description and topics](https://www.stat.berkeley.edu/~songmei/Teaching/STAT210A_Fall2022/index.html) motivate the decision-support and statistical-decision components respectively. [UC San Diego DBMI, MED 264](https://dbmi.ucsd.edu/education/courses/index.html) places decision support among biomedical informatics applications. These sources establish curriculum scope, not the inequalities.

## 1. Write down who knows what

Fix finite nonempty state, signal and action sets $S,Y,D$. A prior $p$ is nonnegative and sums to one. Each state has a row-stochastic experiment $K(y\mid s)$; define $w_{sy}=p_sK(y\mid s)$. A loss $L(s,a)$ is a finite real number. Without observation choose a single $a\in D$; with observation choose any function $d:Y\to D$, before learning the hidden state. The same actions and losses are available in both cases. Define the column loss $h_y(a)=\sum_s w_{sy}L(s,a)$. Then

$$
R_0=\min_{a\in D}\sum_y h_y(a),\qquad R_K=\min_{d:Y\to D}\sum_y h_y(d(y))=\sum_y\min_{a\in D}h_y(a).
$$

The last equality is not an exchange of an arbitrary minimum and sum: independently choose an attaining minimizer in **each** column. If $\sum_s w_{sy}=0$, every choice contributes zero, and no posterior is needed. Exercise: restrict the admissible policies to constants. The second minimum over policies is then $R_0$ even when the sum of column minima is strictly smaller.

## 2. Bound the value of partial and perfect information

Take a fixed minimizer $a_0$. For every $y$, $\min_a h_y(a)\le h_y(a_0)$; sum to get $R_K\le R_0$. Equivalently, the constant policy $d(y)=a_0$ ignores the observation. Equality holds exactly when some fixed action minimizes every positive-mass column: the columnwise differences are nonnegative, so their sum vanishes exactly when each vanishes. These are the loss forms of [nonnegative imperfect-information value](../value-of-information-for-finite-decisions/evii-nonneg.md) and its [equality criterion](../value-of-information-for-finite-decisions/evii-eq-zero-iff.md), using utility $U(a,s)=-L(s,a)$.

With perfect revelation, $R_{\mathrm{perf}}=\sum_s p_s\min_a L(s,a)$: [diagonal evidence reveals the state](../../../../Economics/choice-and-utility/expected-value-of-perfect-information/evii-diagonal-eq-option-value-sub.md). For any policy, bound each state–action loss below by that state's minimum, multiply by the nonnegative joint mass and sum. Hence

$$
0\le R_0-R_K\le R_0-R_{\mathrm{perf}}.
$$

The left difference is the gross value of the given signal; the right is the expected value of perfect information. A signal that changes a posterior but leaves one action optimal on every supported branch has zero decision value. See [Poole and Mackworth, 2nd ed., §9.4, Examples 9.22–9.24 and the properties following 9.23](https://www.cs.ubc.ca/~poole/aibook/2e/html2e/ArtInt2e.Ch9.S4.html).

## 3. Compare experiments without recovering the state

Now allow all randomized policies: each observation indexes a probability vector on the same finite $D$. Their expected loss is linear in each action mixture, so choosing a minimizing pure action in each column attains the randomized optimum too. Suppose a second experiment has finite output $Z$ and $H(z\mid s)=\sum_y K(y\mid s)G(z\mid y)$ for a **single** row-stochastic $G$ independent of $s$ given $y$. For every coarse policy $b(a\mid z)$ use $d(a\mid y)=\sum_z G(z\mid y)b(a\mid z)$. Expanding the sums gives exactly the same conditional action distribution in every state. Thus $R_K\le R_H$ for every common prior and finite loss table, at equal observation cost. The simulation is randomized; the pure-action argument explains why the comparison also holds for *optimal* unrestricted deterministic policies. It does not say every randomized policy is deterministic. This is the garbling-implies-dominance direction, not a proof of its converse; one prior and one loss cannot establish the converse.

See [QuantEcon, “Blackwell’s Theorem on Comparing Experiments,” §§30.2.1–30.2.2, §30.3.1 and Theorem 30.1](https://python.quantecon.org/blackwell_kihlstrom.html). For nonnegative losses, the [kernel data-processing inequality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Decision/Risk/Basic.lean#L238 "ProbabilityTheory.bayesRisk_le_bayesRisk_comp") is the analogous comparison over Markov decision kernels.

**Break a hypothesis.** Let the prior be fair, loss be zero for a correct guess and one otherwise, and $Y$ constant. If the purported coarsener can read the hidden state, it can output that state as $Z$. Then $R_K=1/2$ but $R_H=0$. Such a device is not a $G(z\mid y)$.

## 4. Capstone, part I: what is the offer worth?

Take $p_1=1/5$, sensitivity and specificity both $3/4$, and $L(0,A)=1$, $L(1,B)=2$, other entries zero. The joint masses for states $(0,1)$ are $(4,3)/20$ on $+$ and $(12,1)/20$ on $-$. Without the signal B wins at $2/5$. The four policies, listed as the pair of actions on $(+,-)$, have risks $R(A,A)=16/20$, $R(A,B)=6/20$, $R(B,A)=18/20$, $R(B,B)=8/20$. Perfect state information costs no errors, so the gross partial and perfect values are respectively $1/10$ and $2/5$.

**Price.** An optional observation has a fixed up-front fee $c\ge0$ in loss units, and no other effects. Compare $c+3/10$ with $2/5$: buy for $c<1/10$, either choice for $c=1/10$, skip for $c>1/10$. At $1/20,1/10,3/20$ the paid risks are $7/20,8/20,9/20$; skipping stays at $8/20$. Being *offered* the option still cannot hurt, but being forced to buy at the last price does. See the [general break-even rule](break-even-price.md).

**Coarsen.** Independently flip the reported sign with probability $1/4$. The coarsened sensitivity and specificity are $5/8$. Its state-1 posteriors are $5/17$ on $+$ and $3/23$ on $-$, both below $1/3$. Always B is optimal and the coarsened signal is worth zero even though it remains predictive.

**Sensitivity.** Keep the experiment fixed but replace $L(1,B)=2$ by $b\in[3/2,5/2]$. On $+$ the joint-weighted costs of A and B are $4/20$ and $3b/20$; on $-$ they are $12/20$ and $b/20$. Throughout the interval the informed pair stays $(A,B)$, and B still minimizes prior loss. The value is $b/5-(4+b)/20=(3b-4)/20$, ranging from $1/40$ to $7/40$. At price $1/20$ there is no single strict buying decision valid throughout. Robustness of the *response* is different from robustness of *buying* the signal.

## 5. Capstone, part II: stop or look again?

The first sign has been seen. Once, and only then, one may buy perfect revelation for $d=1/4$ or stop. At a positive-mass history $y$, write $m_y$ for the least conditional loss of stopping and $v_y$ for the expected statewise minimum after revelation. At the preceding chance node average $\min(m_y,d+v_y)$ over the supported histories. This [two-stage rollback](costly-second-look.md) is backward induction: the follow-up decision is a function of the sign, not of the state or the future revelation. See [Poole and Mackworth §9.3, especially §§9.3.2–3](https://www.cs.ubc.ca/~poole/aibook/2e/html2e/ArtInt2e.Ch9.S3.html).

Here $v_+=v_-=0$. On $+$, pay $1/4$ rather than stop at $4/7$; on $-$, stop at $2/13$ rather than pay $1/4$. The risk before seeing the first sign, excluding its acquisition cost, is $(7/20)(1/4)+(13/20)(2/13)=3/16$. A precommitment to always buy the second look costs $1/4$; never buying costs $3/10$. Identify which restriction loses the advantage if the sign arrives after the second purchase must be decided.

## 6. Where the theorem ends

**Frontier question (empirical).** With a fixed offer and preferences, does a signal really arrive before the decision, at the stated cost, with the old action still available? [DECIDE-AI (18 May 2022), Table 2, items 5b, 10a–b and 12](https://pmc.ncbi.nlm.nih.gov/articles/PMC9116198/table/tbl2/) distinguishes intended integration from actual timing, use, workflow changes and disagreement. An evaluation could compare already aggregated counts of on-time and late signals, option availability, and outcomes or costs under prespecified comparison conditions; identification of an effect requires a credible comparison, not just counts of use. Do not treat an unmeasured delay as zero or an observed association as a causal benefit. A workflow supplies evidence about whether assumptions fit. It is not an axiom, and this exercise neither trains a model nor prescribes an action for a patient.
