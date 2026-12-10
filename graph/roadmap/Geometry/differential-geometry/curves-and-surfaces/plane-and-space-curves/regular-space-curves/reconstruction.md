# Recovering shape from bending and twist

Two scalar functions of distance travelled suffice to specify a bending arc in oriented three-space. Curvature chooses the rate at which the tangent turns towards the normal; torsion chooses how their plane rotates. An initial frame and point then fix the entire traversal, not merely its image. Dropping those initial data leaves exactly the freedom to rotate and translate.

## Expansion

- Given smooth functions $k>0$ and $q$ on a real interval $I$ of positive length (one-sided derivatives at any included endpoints), define the frame equation for the matrix $F$ of columns $T,N,B$ by $F'=FA$, where the columns of $A$ are $(0,k,0)$, $(-k,0,q)$ and $(0,-q,0)$. Fix a positive orthonormal initial frame at $s_0\in I$.
- The frame IVP has a unique solution on all of $I$. On any compact subinterval containing $s_0$, extend the coefficients constantly past its ends and use linear existence and uniqueness; the solutions agree on overlaps. This requires no bound near an omitted endpoint of $I$.
- The Gram matrix $G=F^{\mathsf T}F$ solves $G'=A^{\mathsf T}G+GA$ with initial value the identity. Since $A$ is skew-symmetric, uniqueness keeps $G$ the identity and continuity keeps $\det F=+1$.
- Integrating the first column starting at $p$ gives a smooth unit-speed curve. Its principal normal is the second column because $k>0$, and its signed torsion is $q$. This is the unique solution with the specified frame and point.
- The same construction gives a $C^m$ curve for integer $m\ge3$ when $k>0$ is $C^{m-2}$ and $q$ is $C^{m-3}$: the frame is $C^{m-2}$, and $T'=kN$ gains the derivative needed for the tangent.
- Two unit-speed curves on the same interval with identical $k,q$ at corresponding times differ by a unique proper Euclidean motion: match the positive frames and points at one time, then use uniqueness. There is no implicit shift in the distance parameter.
- For a rigid motion $x\mapsto Qx+b$, curvature is unchanged and torsion is multiplied by $\det Q$. Reversing traversal instead sends $T,B$ to their negatives and leaves $N$ and the torsion value unchanged at corresponding points.
- In an oriented plane, prescribe any real-valued $k\in C^{r-2}(I)$ for an integer $r\ge2$, allowing $k$ to vanish or change sign. Given a point and unit tangent of angle $\theta_0$ at $s_0$, the angle $\theta(s)=\theta_0+\int_{s_0}^s k(u)\,du$ and the unit direction $(\cos\theta,\sin\theta)$ are $C^{r-1}$. Integrating that direction from the given point yields the unique $C^r$ unit-speed curve with those initial data and signed curvature $k$. Without the initial data it is unique up to rotation and translation in the plane, with the same distance parameter $s$.
- The coefficient matrices $A(s)$ commute pairwise exactly when $q/k$ is constant on $I$. In that case $F(s)=F(s_0)\exp(\int_{s_0}^s A(u)\,du)$; ordinary exponentiation of the integral is not a general solution rule for varying ratios.

## Depends on

- [The signed frame equations](frame.md)
- [Integration of a prescribed unit tangent](prescribed-tangent.md)

## Proof depends on

- [Existence and uniqueness for a continuous homogeneous linear system](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Commuting coefficients in a state-transition matrix](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/state-transition-matrix-of-a-time-varying-system-is-not-the-exponential-of-the-integral.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §5F, Th. 5.14 and proof, pp. 51–53 (smooth prescribed data and initial frames); §§6A–B, Th. 6.2, pp. 54–56 (the plane construction with signed data).
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, §8.1.1, Prop. 8.1, p. 301 (signed planar data), and §8.1.2, pp. 303–307, especially Prop. 8.3, Lemma 8.4 and the remark following its proof (regularity, proper motions and commuting systems). With $B'=-qN$ here, the input for Paulin's torsion in equation (35) is $-q$.
