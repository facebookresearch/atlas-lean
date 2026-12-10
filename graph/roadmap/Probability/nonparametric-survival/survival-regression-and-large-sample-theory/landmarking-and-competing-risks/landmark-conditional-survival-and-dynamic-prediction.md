# Landmark conditional survival and dynamic prediction

Landmarking constructs dynamic survival predictions at a pre-specified landmark time $s$ by restricting the cohort to subjects still event-free at $s$ and conditioning only on covariate history measured up to $s$.

**Definition.** Let $T > 0$ be an event time on a filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ with survival function $S(t) = \mathbb{P}(T > t)$, and fix a **landmark time** $s \ge 0$ with $S(s) > 0$ and a prediction **horizon** $w > 0$. The **landmark conditional survival probability** at landmark $s$ for horizon $w$ given $\mathcal{F}_s$-measurable covariate history $Z(s)$ is

$$S_{\mathrm{LM}}(s + w \mid s, Z(s)) := \mathbb{P}\bigl(T > s + w \mid T > s,\, Z(s)\bigr).$$

In a **landmark working proportional-hazards model** on the landmark risk set $\{i : T_i > s\}$ (corresponding to [delayed-entry survival data](../left-truncation-and-delayed-entry/delayed-entry-data.md) with common entry time $s$ and administrative censoring at $s + w$), the working hazard for $t \in (s, s + w]$ is modeled as

$$\lambda_{\mathrm{LM}}(t \mid Z(s); s) = \lambda_{0}(t \mid s)\,\exp\bigl(\beta(s)^\mathsf{T} Z(s)\bigr),$$

where $Z(s)$ uses only information realized at or before $s$, preventing conditioning on future post-landmark status changes.

## Depends on

- [Delayed-entry survival data](../left-truncation-and-delayed-entry/delayed-entry-data.md)

## Proof depends on

None.

## Sources

- J. R. Anderson, K. C. Cain, and R. D. Gelber, "Analysis of survival by tumor response", *Journal of Clinical Oncology* 1(11) (1983), 710–719, <https://doi.org/10.1200/JCO.1983.1.11.710>.
- H. C. van Houwelingen, "Dynamic prediction by landmarking in event history analysis", *Scandinavian Journal of Statistics* 34(1) (2007), 70–85, Sections 2–3, <https://doi.org/10.1111/j.1467-9469.2006.00529.x>.
- H. C. van Houwelingen and H. Putter, *Dynamic Prediction in Clinical Survival Analysis*, Chapman & Hall/CRC (2012), Chapter 7, <https://doi.org/10.1201/b11311>.
