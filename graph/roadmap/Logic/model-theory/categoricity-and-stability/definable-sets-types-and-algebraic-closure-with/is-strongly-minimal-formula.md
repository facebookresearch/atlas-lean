# Is Strongly Minimal Formula

The formula $\varphi(x, a)$ is strongly minimal in `M`, in the uniform form: it defines an
infinite set, and for every formula $\psi(x, \bar z)$ there is a bound $k$ such that for every
parameter tuple $b$, either $\varphi(M, a) \cap \psi(M, b)$ or $\varphi(M, a) \setminus \psi(M, b)$
is finite with at most $k$ elements.

Ramsey (just before Def. 6.2) calls $\varphi(x, a)$ strongly minimal if it is minimal in every
elementary extension of `M`. The uniform form implies this
(`IsStronglyMinimalFormula.isMinimalFormula_comp`); the converse, by an ultrapower argument, is
proved in `MathlibExt.ModelTheory.Morley.UniformFiniteness`.
