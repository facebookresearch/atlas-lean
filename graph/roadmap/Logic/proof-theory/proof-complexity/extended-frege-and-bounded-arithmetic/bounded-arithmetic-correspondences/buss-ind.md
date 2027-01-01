# Ordinary induction in bounded arithmetic (IND)

Let $\Gamma$ be a class of formulas in [Buss's language](buss-language.md), with induction variable $x$ and any finite number of parameters, including none. The scheme $\mathrm{IND}(\Gamma)$ consists of the following sentences, one for each $\varphi$ in $\Gamma$, with the parameters suppressed in the notation and universally quantified over the whole implication. Here $x+1$ denotes $x+S0$.

$$
\bigl(\varphi(0)\land\forall x\,(\varphi(x)\to\varphi(x+1))\bigr)\to\forall x\,\varphi(x).
$$

## Sources

Source: `CSLibExt.Logics.FirstOrder.BoundedArithmetic`, `Cslib.Logic.FOL.BoundedArithmetic.IND`.

- Pavel Pudlák, [*Some relations between subsystems of arithmetic and complexity of computations*](https://doi.org/10.1007/978-1-4612-2822-6_19), in *Logic from Computer Science*, MSRI Publications 21, Springer, 1992, §2 (not read; unverified).
