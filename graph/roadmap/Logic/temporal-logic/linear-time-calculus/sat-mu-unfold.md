# The μ unfolding

Let $\mathit{Atom}$ be a type of atoms, $\mathit{val} : \mathbb{N} \to \mathit{Atom} \to \mathrm{Prop}$ an infinite word, with $\mathit{val}(n)(a)$ saying that the atom $a$ holds at position $n$, and $\mathit{env} : \mathbb{N} \to (\mathbb{N} \to \mathrm{Prop})$ an environment assigning a set of positions to each de Bruijn index. For a set of positions $S$, the extended environment $\mathit{extendEnv}(\mathit{env}, S)$ sends index $0$, the variable bound by the fixed-point operator, to $S$ and index $n + 1$ to $\mathit{env}(n)$; $[\![\psi]\!]^{\mathit{val}}_{\mathit{env}}$ is the set of positions at which the formula $\psi$ holds. For every formula $\varphi$ of the linear μ-calculus over $\mathit{Atom}$, the denotation of $\mu\,\varphi$ is a fixed point of the map $S \mapsto [\![\varphi]\!]^{\mathit{val}}_{\mathit{extendEnv}(\mathit{env}, S)}$:

$$[\![\mu\,\varphi]\!]^{\mathit{val}}_{\mathit{env}} = [\![\varphi]\!]^{\mathit{val}}_{\mathit{extendEnv}(\mathit{env}, [\![\mu\,\varphi]\!]^{\mathit{val}}_{\mathit{env}})}.$$

Both sides are sets of positions, so the equation holds at every position. Here $[\![\mu\,\varphi]\!]^{\mathit{val}}_{\mathit{env}}$ is the set of positions that lie in every set $S$ with $[\![\varphi]\!]^{\mathit{val}}_{\mathit{extendEnv}(\mathit{env}, S)} \subseteq S$. The map is monotone because negation occurs only on atoms.

## Sources

- A. Tarski, "A lattice-theoretical fixpoint theorem and its applications", *Pacific Journal of Mathematics* 5(2), 1955, Theorem 1, p. 286: for an increasing function $f$ on a complete lattice, the meet of all $x$ with $f(x) \le x$ and the join of all $x$ with $x \le f(x)$ are fixpoints of $f$.
