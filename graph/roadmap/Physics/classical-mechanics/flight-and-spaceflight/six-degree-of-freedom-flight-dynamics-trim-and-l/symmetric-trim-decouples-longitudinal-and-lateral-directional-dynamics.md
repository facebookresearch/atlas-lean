# Symmetric trim decouples longitudinal and lateral-directional dynamics

Consider a rigid aircraft whose mass distribution and aerodynamic force and moment maps are invariant under reflection in its body $xz$-plane, the plane of symmetry. Use body axes with $x$ and $z$ in that plane. Linearize the [six-degree-of-freedom body equations](six-dof-body-equations.md) about a trimmed flight condition that is itself symmetric, meaning zero sideslip, roll rate, yaw rate and bank angle, with symmetric control settings.

Split the perturbation state and controls into:
- *longitudinal*: $u, w, q, \theta$, with elevator and throttle;
- *lateral-directional*: $v, p, r, \phi$, with aileron and rudder.

Let the mass be positive and the inertia tensor about the centre of mass be positive definite. Work on an open, reflection-invariant state–control domain with $\cos\theta\ne0$. On it the force and moment maps are differentiable and transform under reflection as $(X,-Y,Z)$ and $(-L,M,-N)$. At every domain point a motion of the same body realises the six-degree-of-freedom equations at time zero: its orientation and centre-of-mass coordinates are $C^2$ there, its body and angular velocities are $(u,v,w)$ and $(p,q,r)$, and their derivatives are the corresponding components of the field $f$. Inertial gravity $(0,0,g)$, with $g>0$, has body components $g(-\sin\theta,\sin\phi\cos\theta,\cos\phi\cos\theta)$. The attitude components are $\dot\theta=q\cos\phi-r\sin\phi$ and $\dot\phi=p+(q\sin\phi+r\cos\phi)\tan\theta$. At the trim in this domain, $v=p=r=\phi=0$, aileron and rudder are zero, $f=0$, and $f$ is differentiable.

**Theorem.** In the linearized equations $\dot x = Ax + Bu$, the matrices $A$ and $B$ are block diagonal with respect to this split. At the trim the first derivatives of $X,Z,M$ vanish on purely lateral-directional state and control perturbations, and those of $Y,L,N$ vanish on purely longitudinal perturbations. In particular the products of inertia satisfy $I_{xy} = I_{yz} = 0$, while $I_{xz}$ may be nonzero and couples only roll and yaw.

## Background

- [The trim is a relative equilibrium](trim-relative-equilibrium.md)
- [The trim Jacobian is block diagonal](longitudinal-jacobian-eq-from-blocks.md)

## Sources

- *Dynamical Equations for Flight Vehicles*, Chapter 4 of the course notes for MAE 5070, Cornell University, <https://courses.cit.cornell.edu/mae5070/DynamicEquations.pdf>:
    - Section 4.1: body axes in the symmetry plane, and $I_{xy} = I_{yz} = 0$ by vehicle symmetry;
    - Section 4.2: the linearized force and moment equations (4.25)–(4.26);
    - Section 4.3: the decoupled longitudinal and lateral-directional aerodynamic dependencies (4.27)–(4.28), exact for the lateral forces and moments and correct to first order for the converse.
- J. How, *16.61 Aerospace Dynamics*, Lecture AC-3 "Aircraft lateral dynamics: spiral, roll, and Dutch roll modes", MIT OpenCourseWare, 2003, <https://ocw.mit.edu/courses/16-61-aerospace-dynamics-spring-2003/1f0a14b69fb824f3892ddb008b037b80_lecture18.pdf>: the lateral state $(v, p, r, \phi)$ with its $A$ and $B$ matrices, and the spiral, roll and Dutch roll modes.
