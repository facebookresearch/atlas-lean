# A finite reference measure for an s-finite measure

Let $\mu$ be an s-finite measure, meaning a countable sum of finite measures. Mathlib chooses a finite measure with the same null sets as $\mu$, taking $\mu$ itself if it is finite, and normalizes that measure on the whole space. The resulting finite reference measure is zero for $\mu=0$ (including an empty space), and a probability measure for nonzero $\mu$. For finite nonzero $\mu$ it is $\mu$ divided by its total mass; for a probability measure it is unchanged. The construction requires s-finiteness and makes no choice for measures outside that hypothesis.

## Idea

Two measures with the same null sets agree on which exceptions can be ignored, even when their total masses are very different. A finite reference measure can therefore retain almost-everywhere statements without retaining the original scale.

## Statements

- [Normalizing a finite measure with the same null sets](normalizing-a-finite-measure-with-the-same-null.md)
