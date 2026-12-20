# Negative predictive value

Let $D$ (disease) and $T$ (positive test) be measurable events on a probability space with $P(D \cap T) = \pi\,\mathrm{se}$, $P(D \cap T^c) = \pi(1 - \mathrm{se})$, $P(D^c \cap T) = (1 - \pi)(1 - \mathrm{sp})$ and $P(D^c \cap T^c) = (1 - \pi)\mathrm{sp}$, for a prevalence $\pi$, sensitivity $\mathrm{se}$ and specificity $\mathrm{sp}$. If $(1 - \pi)\mathrm{sp} + \pi(1 - \mathrm{se}) \ne 0$, then

$$\frac{P(D^c \cap T^c)}{P(T^c)} = \frac{(1 - \pi)\mathrm{sp}}{(1 - \pi)\mathrm{sp} + \pi(1 - \mathrm{se})}.$$

Lean's totalized real division (`0 / 0 = 0`) does not use the nonzero-denominator hypothesis in the proof, so it is `_`-prefixed in the Lean signature while retained to exclude null conditioning events where the algebraic ratio is not a predictive value.
