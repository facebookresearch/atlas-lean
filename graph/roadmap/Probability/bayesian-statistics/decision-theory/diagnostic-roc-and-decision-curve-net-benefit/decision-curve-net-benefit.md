# Decision-curve net benefit

Decision-curve net benefit evaluates a binary diagnostic or prediction rule at a decision threshold probability $p_t$ by subtracting the odds-weighted false-positive proportion from the true-positive proportion.

**Definition.** Let $D \in \{0, 1\}$ be a binary disease-state random variable with prevalence $\pi = \mathbb{P}(D = 1) \in (0, 1)$, and let $\hat{D} \in \{0, 1\}$ be a measurable binary decision rule (where $\hat{D} = 1$ denotes intervention). Write $\mathrm{TPR} = \mathbb{P}(\hat{D} = 1 \mid D = 1)$ and $\mathrm{FPR} = \mathbb{P}(\hat{D} = 1 \mid D = 0)$ for the rule's sensitivity and false-positive rate. For a **threshold probability** $p_t \in (0, 1)$ reflecting the relative harm-to-benefit odds $w(p_t) = p_t / (1 - p_t) > 0$ of a false positive versus a true positive, the **Vickers–Elkin net benefit** of $\hat{D}$ at $p_t$ is

$$\mathrm{NB}(\hat{D}; p_t) = \mathbb{P}(\hat{D} = 1, D = 1) - \mathbb{P}(\hat{D} = 1, D = 0)\,\frac{p_t}{1 - p_t} = \pi\,\mathrm{TPR} - (1 - \pi)\,\mathrm{FPR}\,\frac{p_t}{1 - p_t}.$$

## Remarks

The source's claims beyond the statement above. Vickers, Van Calster and Steyerberg, BMJ 2016;352:i6, “Net benefit and decision curves”, final algorithm step: every step is repeated for every marker, model or test the study considers, and also for the two default strategies, which treat all men, or none, as though the result were positive.

## Sources

- A. J. Vickers and E. B. Elkin, "Decision curve analysis: a novel method for evaluating prediction models", *Medical Decision Making* 26(6) (2006), 565–574 (net benefit and treat-all/treat-none curves), <https://doi.org/10.1177/0272989X06295361>.
- A. J. Vickers, B. Van Calster, and E. W. Steyerberg, "Net benefit approaches to the evaluation of prediction models, molecular markers, and diagnostic tests", *BMJ* 352 (2016), i6, <https://doi.org/10.1136/bmj.i6>.
