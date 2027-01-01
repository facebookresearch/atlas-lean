# Pullback of a measure along a function

Let $f:X\to Y$ be a function between measurable spaces and let $\mu$ be a measure on $Y$. If $f$ is injective and the image of each measurable subset of $X$ is $\mu$-null-measurable (equal to a measurable set up to a null set), the pullback is the measure on $X$ assigning a measurable $S$ the mass $\mu(f(S))$. If either test fails, Mathlib defines the pullback to be the zero measure. For zero $\mu$ or empty $X$ the result is zero as well. Measurability of $f$ is not part of these tests.

## Idea

A pushforward asks which inputs reach a target event. This pullback instead measures the image of a source event. Injectivity prevents disjoint events in the source from acquiring overlapping images and hence being counted twice.

## Statements

- [A measure obtained from masses of direct images](a-measure-obtained-from-masses-of-direct-images.md)
- [Integrating over a measurable subset as a space of its own](integrating-over-a-measurable-subset.md)
