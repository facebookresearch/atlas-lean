# Polynomial induction in bounded arithmetic (PIND)

Let $\Gamma$ be a class of formulas in [Buss's language](buss-language.md), with induction variable $x$ and any finite number of parameters, including none. The scheme $\mathrm{PIND}(\Gamma)$ consists of the following sentences, one for each $\varphi$ in $\Gamma$, with the parameters suppressed in the notation and universally quantified over the whole implication:

$$
\bigl(\varphi(0)\land\forall x\,(\varphi(\lfloor x/2\rfloor)\to\varphi(x))\bigr)\to\forall x\,\varphi(x).
$$

## Sources

Source: `CSLibExt.Logics.FirstOrder.BoundedArithmetic`, `Cslib.Logic.FOL.BoundedArithmetic.PIND`.

- Pavel Pudlák, [*Some relations between subsystems of arithmetic and complexity of computations*](https://doi.org/10.1007/978-1-4612-2822-6_19), in *Logic from Computer Science*, MSRI Publications 21, Springer, 1992, §2 (not read; unverified).
