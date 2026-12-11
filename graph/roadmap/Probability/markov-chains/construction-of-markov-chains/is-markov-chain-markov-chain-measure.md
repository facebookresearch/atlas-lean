# The coordinate process of the canonical Markov chain is a Markov chain

Let `S` be a
nonempty standard Borel space, `κ` a Markov kernel from `S` to `S` and `μ` a probability measure
on `S`, and let `P_μ = markovChainMeasure κ μ` be the canonical Markov chain measure on the path
space `S^ℕ`. Write `Xₙ(ω) = ωₙ` and `ℱₙ = σ(X₀, …, Xₙ)` (`Filtration.piLE`). Then `(Xₙ)` is
adapted to `(ℱₙ)` and, for every `n ∈ ℕ` and every measurable `B ⊆ S`,
`P_μ(X_{n+1} ∈ B | ℱₙ) = κ(Xₙ, B)` `P_μ`-almost surely: `(Xₙ)` satisfies `IsMarkovChain` with
transition kernel `κ`.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019), §5.2, Theorem 5.2.1 (checked against the author's PDF, Version 5, January 11, 2019), and S. Sheffield, 18.175 Theory of Probability, MIT OpenCourseWare (Spring 2014), Lecture 30, slide 19, and Lecture 31, slide 12: the coordinate process under the canonical measure `P_μ` is a Markov chain with transition probability `κ`, for `ℱₙ = σ(X₀, …, Xₙ)` in Durrett. Both build `P_μ` with Kolmogorov's extension theorem (Durrett on a nice space); `markovChainMeasure` is Mathlib's Ionescu–Tulcea trajectory measure. The proof, which follows `FiniteMarkovChain.isFiniteMarkovChain_markovChainMeasure`, combines the conditional distributions of the canonical measure (`markovChainMeasure_condDistrib`, from Mathlib's `Kernel.condDistrib_trajMeasure`) with Mathlib's `condExp_ae_eq_integral_condDistrib`.
