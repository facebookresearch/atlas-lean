# Classical field theory: from action to boundary flux

A particle has one energy at each instant. A field can lose energy near one point and gain it near another. What replaces the particle's conservation law, and when is the energy inside a fixed region actually constant?

## Reading order

1. **Vary a path, then a field.** Start with the [charged-particle Lagrangian](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/charged-particle-in-an-electromagnetic-field.md) and [particle energy under time translations](../../classical-mechanics/particles-and-oscillations/noether-symmetries-and-conservation/energy-function-conservation.md). Review integration by parts, the chain rule, and the fundamental lemma of the calculus of variations: a continuous function that integrates to zero against every smooth interior test function vanishes there.
2. **Identify what flows.** Derive the [energy current for time translations](time-translation-energy-current.md). No boundary condition is needed for this local identity.
3. **Work the scalar example.** In the [finite-interval capstone](scalar-field-interval-energy.md), keep the endpoint terms until the end. Compare a reflecting boundary with a window through which a wave travels.
4. **Change the field, not the method.** Vary a four-potential below and compare the scalar energy current with the electromagnetic [Poynting flux](../electrodynamics/poynting-theorem.md).

## From endpoints to a boundary

For a smooth path $q:[t_0,t_1]\to\mathbb R^n$, write $S[q]=\int_{t_0}^{t_1}L(q,\dot q)\,dt$. Perturb it to $q+s\eta$, differentiate at $s=0$, and integrate the $L_{\dot q}\cdot\dot\eta$ term by parts:

$$
\delta S=\int_{t_0}^{t_1}(L_q-\tfrac{d}{dt}L_{\dot q})\cdot\eta\,dt+[L_{\dot q}\cdot\eta]_{t_0}^{t_1}.
$$

Fixing the endpoint positions means $\eta(t_0)=\eta(t_1)=0$, not $\dot q(t_0)=\dot q(t_1)=0$. Stationarity for every such perturbation gives the Euler–Lagrange ODE; it does not assert a minimum.

Now each point $x$ has a field value $\phi(t,x)\in\mathbb R$. On $R=[t_0,t_1]\times[a,b]$, take a first-order density $\mathcal L(u,v,w)$ of class $C^2$, evaluated at $(u,v,w)=(\phi,\phi_t,\phi_x)$, and set $S[\phi]=\iint_R\mathcal L\,dt\,dx$. Assume the field and variation extend smoothly to a neighborhood of $R$. Write $p=\mathcal L_v$ and $r=\mathcal L_w$. Integration by parts now has **two** boundary contributions:

$$
\delta S=\iint_R(\mathcal L_u-\partial_t p-\partial_x r)\eta\,dt\,dx
+\int_a^b[p\eta]_{t_0}^{t_1}\,dx+\int_{t_0}^{t_1}[r\eta]_a^b\,dt.
$$

Here $[f]_a^b=f(b)-f(a)$. Interior test functions give the Euler–Lagrange **PDE** $\partial_t p+\partial_x r=\mathcal L_u$. With prescribed boundary values, the variation vanishes there. Alternatively, if the time slices are fixed but the two spatial endpoint values are free to vary independently, stationarity also requires $r=0$ at each spatial end (no added boundary action). This is a condition on the field, not on the test function. In the capstone $r=-c^2\phi_x$, so these free ends are reflecting Neumann ends. Prescribing a time-varying boundary value instead can do work even though its variation is zero.

## Scalar current and worked capstone

Read the current first with a general density. Then substitute the three slots of the quadratic density and keep the two ends of the interval separate.

- [Energy current for time translations of a scalar field](time-translation-energy-current.md)
- [Energy balance for a real scalar field on a finite interval](scalar-field-interval-energy.md)
- [Field Hamiltonian for a statically loaded scalar wave](field-hamiltonian-for-a-statically-loaded-scalar-wave.md)

## A second variation: vacuum electromagnetism

Use rationalized units $c=\epsilon_0=\mu_0=1$ **in this section only**. Set $x^0=t$, use $\eta_{\mu\nu}=\operatorname{diag}(1,-1,-1,-1)$ to raise and lower indices, and sum repeated spacetime indices. For $A^\mu=(V,\mathbf A)$, define $F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu$. Then $\mathbf E=-\nabla V-\partial_t\mathbf A$ and $\mathbf B=\nabla\times\mathbf A$. The source-free density is $\mathcal L=-F_{\mu\nu}F^{\mu\nu}/4=(|\mathbf E|^2-|\mathbf B|^2)/2$.

On a bounded spacetime box take a smooth potential and a variation $\delta A_\nu$ that vanishes on its boundary. Antisymmetry makes the two terms from varying $F_{\mu\nu}$ equal. Thus

$$
\delta\mathcal L=-F^{\mu\nu}\partial_\mu\delta A_\nu
=(\partial_\mu F^{\mu\nu})\delta A_\nu-\partial_\mu(F^{\mu\nu}\delta A_\nu).
$$

The last divergence integrates to a boundary term and drops out for these variations. The four interior equations are $\partial_\mu F^{\mu\nu}=0$: Gauss's electric law and the vacuum Ampère–Maxwell law. The other two Maxwell laws follow from $F=dA$ (commuting mixed derivatives), **not** from four further variations. See the existing [potential and gauge article](../electrodynamics/lorenz-gauge-wave-equations.md); no gauge choice is needed for this derivation.

The field energy density is $(|\mathbf E|^2+|\mathbf B|^2)/2$ and its outward flow is measured by $\mathbf E\times\mathbf B$. The Poynting article restores SI constants and includes work on charges. In vacuum that work term vanishes. On a fixed spatial box the [six-face divergence theorem](../electromagnetic-fields-and-waves/charge-conservation-through-the-faces-of-a-box/sum-box-outward-flux-eq-integral-diverge.md) turns local conservation into minus the net outward energy flux, just as the two endpoint currents do on the line.

## Sources and scope

- **Level:** Trinity College Dublin, [MAU34401, prerequisites, learning outcomes and module content](https://www.maths.tcd.ie/undergraduate/modules2324/MAU34401.php), places scalar and vector Lagrangians after advanced classical mechanics. This route selects its variational and conservation-law topics, not its entire syllabus.
- **Particle action:** David Tong, *Classical Dynamics*, [§2.1, The Principle of Least Action](https://www.damtp.cam.ac.uk/user/tong/dynamics/dynhtml/S2.html#SS1), varies a mechanical path with fixed endpoints and retains the boundary term in the integration by parts.
- **Derivations:** David Tong, *Classical Field Theory*, [§1.1, Eqs. (1.5)–(1.8)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS1.SSSx2) for the action, first variation and total divergence; [§1.1.1](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS1.SSS1) for the signature and scalar equation; [§1.1.3, Eqs. (1.20)–(1.23)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS1.SSS3) for the vacuum potential; [§§1.3.1–1.3.2](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS3.SSS1) for currents, regional balances and translations. The finite rectangle above retains the boundary divergence before any boundary data are imposed.
- **What is proved:** the linked box-flux theorem is proved in Atlas. Pinned Physlib proves a [criticality criterion for smooth finite-action fields](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/Local/EulerLagrangeEquation.lean#L86-L91) in its compactly supported variation setting, and defines the [massive wave operator](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalFieldTheory/KleinGordon/Basic.lean#L63-L71). Neither is the worked endpoint balance. The two scalar articles are planned mathematical statements; their displayed derivations are informal.
- **What depends on the model:** conservation follows for sufficiently smooth solutions of the stated classical model. It neither proves that a solution exists for arbitrary data nor establishes that a particular experimental system has that Lagrangian or those boundary conditions.
