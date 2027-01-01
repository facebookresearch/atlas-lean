# The bounded formula classes $\Sigma^b_i$

For each integer $i\ge 0$, $\Sigma^b_i$ is defined jointly with [$\Pi^b_i$](buss-pi-b.md) in [Buss's language](buss-language.md). A bounded quantifier has the form $(\forall x\le t)$ or $(\exists x\le t)$ with $x$ absent from the term $t$. It is sharply bounded if $t=|s|$ syntactically, for a term $s$.

At level zero both classes consist of the formulas generated from quantifier-free formulas by implication and sharply bounded quantification. At each successor level take the least pair satisfying the two sets of rules. The rules for $\Sigma^b_{i+1}$ are:

- Include every formula in $\Pi^b_i$.
- From $\varphi$ in $\Sigma^b_{i+1}$ include $(\exists x\le t)\,\varphi$ and $(\forall x\le |s|)\,\varphi$, where neither term contains $x$.
- Include $\varphi\to\psi$ if $\varphi$ belongs to $\Pi^b_{i+1}$ and $\psi$ belongs to $\Sigma^b_{i+1}$.

The rules for the other class exchange $\Sigma$ with $\Pi$ and $\exists$ with $\forall$.

## Sources

Source: `CSLibExt.Logics.FirstOrder.BoundedArithmetic`, `Cslib.Logic.FOL.BoundedArithmetic.IsSigmaB`.

- Samuel R. Buss, [*Bounded Arithmetic*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/), Bibliopolis, 1986, §2.1, pp. 29–30 (not read; unverified).
- Pavel Pudlák, [*Incompleteness in the finite domain*](https://arxiv.org/abs/1601.01487v2), *Bulletin of Symbolic Logic* 23(4), 2017, §2.3 (not read; unverified).
