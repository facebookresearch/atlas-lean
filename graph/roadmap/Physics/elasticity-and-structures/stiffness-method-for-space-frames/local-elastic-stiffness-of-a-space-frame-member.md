# Local elastic stiffness of a space frame member

Take a straight prismatic member of length $L>0$ with positive axial rigidity $EA$, torsional rigidity $GJ$ and bending rigidities $EI_y,EI_z$ about its two transverse principal axes. Use right-handed local axes with $x$ directed from end 1 to end 2. At each end $i$ write the translations as $(u_i,v_i,w_i)$ and the infinitesimal rotations about the three axes as $(\theta_{xi},\theta_{yi},\theta_{zi})$.

Use the linear elastic part only, with both shear flexibility parameters set to zero. Let $A(C,L)$ denote the two-node axial matrix with rigidity $C$, and $B(C,L)$ the Euler–Bernoulli beam matrix with flexural rigidity $C$, using deflection and slope at each end in that order. Define the local stiffness matrix $k$ by the following four blocks:

| Ordered coordinates | Block |
| --- | --- |
| $(u_1,u_2)$ | $A(EA,L)$ |
| $(\theta_{x1},\theta_{x2})$ | $A(GJ,L)$ |
| $(v_1,\theta_{z1},v_2,\theta_{z2})$ | $B(EI_z,L)$ |
| $(w_1,\theta_{y1},w_2,\theta_{y2})$ | $D^{\mathsf T}B(EI_y,L)D$ |

Here $D=\operatorname{diag}(1,-1,1,-1)$. Entries between distinct blocks are zero. The signs in $D$ use the convention that the slope of the $w$ displacement is minus the rotation about $y$.

## Depends on

- [Stiffness matrix of a two-node axial element](../stiffness-method-for-beams-and-frames/axial-stiffness.md), for both two-coordinate blocks.
- [Stiffness matrix of an Euler–Bernoulli beam element](../stiffness-method-for-beams-and-frames/beam-stiffness.md), for both bending blocks.
- A right-handed local frame and the signed ordering of the twelve real endpoint coordinates above.

## Proof depends on

None; this is a definition.

## Sources

- Henri Gavin, [*Geometric Stiffness Effects in 2D and 3D Frames*](https://people.duke.edu/~hpgavin/cee421/frame-finite-def.pdf), Duke University, CEE 421L, Fall 2012, revision of 28 April 2025, §1, pp. 2–3, for bending without shear deformation; Figure 3 and equations (22)–(25), pp. 9–11, for the coordinates and rotation signs; §6, p. 12, for the elastic matrix, here specialized to $\Phi_y=\Phi_z=0$.
