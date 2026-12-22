# Randomization representation of Markov kernels

Let $P:X\to Y$ be a Markov kernel from a measurable space to a nonempty standard Borel space. There exists a jointly measurable function $f:X\times[0,1]\to Y$ such that for every $x$, the pushforward of uniform measure on the unit interval by $u\mapsto f(x,u)$ is $P(x)$.

## Idea

The same uniform input space works for every starting point. Joint measurability is the extra requirement beyond realizing each individual output law in isolation.

## Statements

- [One uniform variable realizes a Markov transition](one-uniform-variable-realizes-a-markov-transitio.md) (`ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval`)
