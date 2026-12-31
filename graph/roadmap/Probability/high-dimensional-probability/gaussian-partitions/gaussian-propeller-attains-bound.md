# The planar propeller value for Gaussian partition first moments

The statement that, for integers $d\ge2$ and $k\ge3$, the [three closed planar propeller sectors](gaussian-planar-propeller-partition.md), extended in the remaining coordinates, with empty cells for the remaining labels, satisfy the equality below, where $b_i=\int_{A_i}x\,d\gamma_d(x)$ are the unnormalized first moments under the standard Gaussian law:

$$\sum_{i<k}\|b_i\|_2^2=\frac9{8\pi}.$$

The statement is about this construction only. It makes no claim about uniqueness, nor about this value when $d<2$ or $k<3$.

## Depends on

- [First moments of Gaussian partitions](gaussian-partition-moment.md).
- [The three closed propeller sectors and the Gaussian partition condition](gaussian-planar-propeller-partition.md).

## Proof

The coordinate functions are integrable under the Gaussian law. For the sector centered around the positive $u$-axis, polar coordinates have $r\ge0$ and $-\pi/3\le\theta\le\pi/3$. Reflection in that axis gives zero $v$-component. The $u$-component is

$$\frac{1}{2\pi}\int_0^\infty r^2e^{-r^2/2}\,dr\int_{-\pi/3}^{\pi/3}\cos\theta\,d\theta=\sqrt{\frac{3}{8\pi}},$$

using integration by parts and the Gaussian integral for the radial factor $\sqrt{\pi/2}$, and $2\sin(\pi/3)=\sqrt3$ for the angular factor. The remaining coordinates have zero contribution by independence and centering. Rotation gives the same moment norm for each of the other two sectors. Each empty part contributes zero, so adding the three squared norms gives the stated value.

## Remarks

The source's claims beyond the statement above. OpenAI, [*The Gaussian propeller bound in every dimension*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026/main.pdf) (24 September 2026), Theorem 1.1: “The constant is sharp whenever $d\ge2$ and $k\ge3$: three planar sectors of angle $2\pi/3$, multiplied by the orthogonal complement of their plane, attain equality, with any further cells empty.” The source is an unrefereed preprint.

## Sources

- [*The Gaussian propeller bound in every dimension*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026/main.pdf), accompanying manuscript, §1.1 (“The attaining propeller”), for the polar-integral calculation on this page.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
