# Zero-temperature SK Brownian control value

Use an integrable nonnegative, right-continuous, nondecreasing $\gamma$ on $[0,1)$, with zero extension away from that interval. At time $t\in[0,1]$ the control is bounded pointwise by one and is progressive for the natural filtration of Brownian increments after $t$. The payoff at state $x$ is the expected absolute value of $x+B_1-B_t+\int_t^1\gamma(s)a_{s-t}\,ds$, minus one half the expectation of $\int_t^1\gamma(s)a_{s-t}^2\,ds$. Take its real supremum over controls for $\Phi_\gamma(t,x)$. The functional minimized at zero temperature is $\Phi_\gamma(0,0)-\tfrac12\int_0^1t\gamma(t)\,dt$, and the state derivatives refer to that same value. The feedback diffusion and claims about its existence, value identities or minimizing measures are not part of the definition.

Derivatives are totalized as zero when the derivative fails to exist.

## See also

The variant with a broader class of order parameters, its feedback diffusion and its finite Gaussian scheme are on [the value identities and Gaussian approximation](sherrington-kirkpatrick-model/zero-temperature-value-and-gaussian-approximation.md).

## Sources

- [Pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKFullSupport.lean#L12-L66)
- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKValue.lean#L10-L161)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
