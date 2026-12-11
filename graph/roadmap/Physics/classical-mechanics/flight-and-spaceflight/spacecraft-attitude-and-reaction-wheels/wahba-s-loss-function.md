# Wahba's loss function

**Definition.** Let $n \ge 1$, let $b_1, \dots, b_n \in \mathbb{R}^3$ be unit vectors measured in a spacecraft body frame, let $r_1, \dots, r_n \in \mathbb{R}^3$ be the unit vectors of the same directions in a reference frame, and let $a_1, \dots, a_n \ge 0$ be weights. Wahba's loss function is the function on real $3 \times 3$ matrices

$$
L(A) = \frac12 \sum_{i=1}^{n} a_i \,\lVert b_i - A r_i \rVert^2 ,
$$

where $\lVert\cdot\rVert$ is the Euclidean norm and $A r_i$ is compared with $b_i$ in body-frame coordinates. For minimization over $SO(3)$, see [optimal attitude matrices](is-optimal-attitude-matrix.md).

## Sources

- G. Wahba, A least squares estimate of satellite attitude, *SIAM Review* 7(3) (1965), 409, where the problem is posed.
- F. L. Markley, *Statistical Attitude Determination*, NASA Goddard Space Flight Center, review article, NASA Technical Reports Server document 20180000027, [NASA review](https://ntrs.nasa.gov/citations/20180000027), section "Single Frame Methods", subsection "Wahba's Problem", Eqs. (1) and (2): the loss function with nonnegative weights, inverse-variance weighting and invariance under a common positive rescaling of all weights, and the identity $b_i = A r_i$ for error-free measurements.
- F. L. Markley, *Attitude Determination Using Two Vector Measurements*, NASA Goddard Space Flight Center, 1998, NASA Technical Reports Server document 19990052720, [NASA tutorial](https://ntrs.nasa.gov/citations/19990052720), section "The Optimal Solution", Eq. (15), and the Introduction, for the convention that the attitude matrix rotates reference-frame vectors into the body frame.
