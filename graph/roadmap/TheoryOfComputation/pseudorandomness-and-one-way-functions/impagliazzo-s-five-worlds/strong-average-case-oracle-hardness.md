# Strong average-case hardness against oracle circuits

Fix an oracle $O$ and a language $L$ of bit strings. In Wee's model $L$ is **strongly hard on average** relative to $O$ if there is a negligible function $\varepsilon$ with $0\le 1/2-\varepsilon(n)\le 1/2$ such that for every family $(C_n)$ of polynomial-size circuits with access to $O$, for all sufficiently large $n$,

$$
\Pr_{x\sim U_n}\!\left[C_n^O(x)\ne L(x)\right]>\tfrac12-\varepsilon(n).
$$

Here $U_n$ is uniform on $n$-bit strings, $L(x)$ is the membership bit, and negligible means eventually smaller than every inverse positive polynomial. The circuits are nonuniform: their sizes have a common polynomial bound, but there need not be an algorithm producing them. Wee uses a family of oracle components indexed by length; on inputs of a given length the machine or circuit queries only one component, with index polynomially related to the input length.

## Depends on

- [Oracle circuits](../../circuit-complexity/hardness-magnification/oracle-circuits-and-local-circuit-classes.md)
- [Negligible functions](../../complexity-classes/time-and-space-complexity-classes/negligible.md)

## Proof depends on

None.

## Sources

- H. Wee, *Finding Pessiland*, TCC 2006, §§2.1–2.2, especially Definition 2, and §2.4 for oracle access. <https://www.cs.columbia.edu/~hoeteck/pubs/pessiland-tcc06.pdf>
