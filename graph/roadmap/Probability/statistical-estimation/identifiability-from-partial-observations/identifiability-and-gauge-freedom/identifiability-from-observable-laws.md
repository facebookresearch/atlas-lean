# What can the observation law tell us?

A recorder reports a success only when two independent switches are both on. If it reports successes a quarter of the time, do the switches each turn on half the time? The question is not how well we measured one quarter. It is whether different switch probabilities give exactly the same recordings.

## 1. Ask what is constant on an equivalence class

**Prerequisites.** Read a two-by-two probability table, multiply independent-event probabilities, and multiply a matrix by a vector. The [Bernoulli point masses](../../../random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-measure-real-singleton.md) give the probability of each binary outcome. No asymptotics or optimization is needed.

Fix a model, a parameter space $\Theta$, and what is recorded. Write $P_\theta$ for the law of that record, not the law of everything the model generates. Two parameter points are **observationally equivalent** if $P_\theta=P_{\theta'}$: they assign the same probability to every observable event. Equality of laws is reflexive, symmetric and transitive, so it partitions $\Theta$ into classes. The class of $\theta$ (the *fiber* over its law) is $[\theta]=\{\theta'\in\Theta:P_{\theta'}=P_\theta\}$.

The full parameter is **globally identifiable** if every class is a singleton: the map $\theta\mapsto P_\theta$ is injective. A **functional** $g(\theta)$ is identifiable if it is constant on each class. It need not distinguish the members: if two parameters give the same law, they must agree on the *answer* $g$. See the [criterion for a real-valued functional](identification-and-non-identification/is-identified-by.md) and its [two-point refutation](identification-and-non-identification/not-is-identified-by-of-eq-of-ne.md).

**Local is not global.** At a point $\theta_0$ in a topological parameter space, local identification means that some neighborhood of $\theta_0$, relative to $\Theta$, contains no *other* point with law $P_{\theta_0}$. Try this with the switches: assume they are independent with on-probabilities $1/2+t$ and $1/2-t$, where $-1/2\le t\le1/2$. Their joint-on probability is $1/4-t^2$. At $t=1/4$ the only other point giving the same record law is $-1/4$. A small interval about $1/4$ excludes it, but the full parameter space does not. This is a restriction of the switch model; it does not make either switch probability identifiable in the unrestricted model. **Check:** which of $t$ and $|t|$ is constant on each class of the restricted model? Only $|t|$: the record determines $t^2$, not its sign.

## 2. Find a direction the design cannot see

Use the [three-cell history-matching example](nullspace-ambiguity-in-history-matching.md). Its two design rows are $(1,1,0)$ and $(0,1,1)$. Before reading the solution, apply both rows to $x=(1,1,1)$ and to $x'=(3/2,1/2,3/2)$. Do the readings determine the total inventory? Do they determine the difference between the first and last cells?

Both vectors give $(2,2)$, yet their totals are $3$ and $7/2$. Their difference is half the invisible direction $(1,-1,1)$. In contrast, subtracting the two readings gives $x_1-x_3$ for **every** vector. This is a [row-space certificate](estimable-linear-functions.md): the difference of the two rows is $(1,0,-1)$, which annihilates the kernel; $(1,1,1)$ does not.

To turn this into a claim about **laws**, let the record be $Z=Gx+\varepsilon$, with the *same*, integrable, mean-zero noise law for every $x$. Equal $Gx$ gives the same translated law; conversely the law determines $\mathbb E Z=Gx$. Thus it identifies $x_1-x_3$, although one noisy difference need not equal that value. A mean equation alone would not justify saying the whole laws agree: a variance that changes with $x$ could distinguish equal means.

## 3. Change the record, not the sample size

Work through [one light, two switches](identifying-two-bernoulli-switches.md). First produce two distinct parameter pairs with the same light distribution. Then keep the first switch reading as well: recover both probabilities when possible and find the whole equivalence class when it is not. The new column changes the law available to the statistician; collecting more rows of the old column does not.

**Exit check.** In the augmented record, suppose the first switch never turned on in 20 trials. Is that equivalent to knowing that its on-probability is zero? No: at $p=1/100$ that record of the first switch has probability $(99/100)^{20}\approx0.818$ under independent repetitions. The *population law* then identifies the second probability, even though this sample tells us nothing about it. At $p=0$, *every* possible sample lacks that information. This is the distinction between weak finite-sample information and structural non-identifiability.

## Reading notes

- Moulinath Banerjee, [Statistics 612, *Regular Parametric Models and Likelihood Based Inference*](https://dept.stat.lsa.umich.edu/~moulib/stat612-notes-1.pdf#page=1), opening paragraph: identifiability as a one-to-one parametrization. The boundary cases here are calculated directly, not by applying regular-model asymptotics.
- Diana Cole, [*Identifiability*](https://www.kent.ac.uk/smsas/personal/djc24/DianaCole_Identifiability_Mexico2017.pdf#page=5), §§1.1–1.4, slides 5–10: a product of parameters, global versus local identification, intrinsic versus data-specific problems, likelihood ridges and the role of priors.
- Mark P. Little, Wolfgang F. Heidenreich and Guangquan Li, [*Parameter Identifiability and Redundancy: Theoretical Considerations*](https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0008915), Analysis, “General Considerations on Parameter Identifiability,” Definitions 1 (first two definitions). For functionals, see Guillaume Basse and Iavor Bojinov, [*A General Theory of Identification*](https://www.hbs.edu/ris/Publication%20Files/20-086%20A%20general%20theory%20of%20identification%2002182020_a6665035-b4f5-4a55-aec8-e2f8089ba636.pdf), §2.2, Definition 4: a target must take one value throughout a fiber of the observation map.
- Russell V. Lenth, [*Estimability Tools for Package Developers*](https://journal.r-project.org/articles/RJ-2015-016/RJ-2015-016.pdf#page=3), “Theory of estimability: General results,” pp. 197–198: the row-space and nullspace criteria. The common-noise model in lesson 2 explains when this mean calculation also decides equality of laws.
