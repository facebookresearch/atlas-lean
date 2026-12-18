# Quantum electrodynamics

**Graduate module within a QFT course.** A photon is described by more polarization four-vectors than it has physical polarizations. Why does changing the representative leave a Compton scattering rate unchanged? The answer involves two different cancellations: one in a classical covariant derivative and one between quantum amplitudes.

**Before starting:** assume elementary QFT (external states, vertices and propagators), special relativity, four-vectors and Dirac spinors. For a refresher, use Tong's [§4, “The Dirac Equation”](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S4.html) and [§6.2, photon quantization](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S6.html#SS2). The [MIT 8.324 syllabus](https://ocw.mit.edu/courses/8-324-relativistic-quantum-field-theory-ii-fall-2010/pages/syllabus/) places the QED gauge principle in lecture 2, after a first QFT course and before Yang–Mills theory. This route takes the Abelian interaction from [Tong, §6](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S6.html); free-field quantization, general variational calculus and non-Abelian color belong to other modules.

## 1. Couple a photon to a current (classical fields)

Use $\hbar=c=1$, $\eta=\mathrm{diag}(1,-1,-1,-1)$ and a signed charge coupling $e$. Let $\chi(x)$ be a smooth real function. A local $U(1)$ change is $\psi'=e^{-ie\chi}\psi$, $A'_\mu=A_\mu+\partial_\mu\chi$. The ordinary derivative differentiates the phase as well as the spinor. With $D_\mu=\partial_\mu+ieA_\mu$, the two extra terms cancel:

$$
D'_\mu\psi'=e^{-ie\chi}\bigl(\partial_\mu\psi-ie(\partial_\mu\chi)\psi+ie(A_\mu+\partial_\mu\chi)\psi\bigr)=e^{-ie\chi}D_\mu\psi.
$$

The curl $F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu$ is unchanged because mixed derivatives commute. Expanding $\bar\psi(i\gamma^\mu D_\mu-m)\psi$ gives the interaction $-A_\mu J^\mu$, with $J^\mu=e\bar\psi\gamma^\mu\psi$. Maxwell's equation $\partial_\mu F^{\mu\nu}=J^\nu$ requires $\partial_\nu J^\nu=0$: contracting the symmetric pair of derivatives with the antisymmetric $F$ gives zero. Equivalently, for a prescribed conserved current the change in the source term is a total divergence, $-J^\mu\partial_\mu\chi=-\partial_\mu(\chi J^\mu)$; its integral vanishes for compactly supported $\chi$. This is an identity about classical fields, not yet a statement about a photon in an S-matrix element. See [Tong, §§6.3–6.3.1, Eqs. (6.554)–(6.561) in the HTML edition](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S6.html#SS3).

## 2. Follow the charge through the two diagrams

Now choose the process $e^-(p)+\gamma(k)\to e^-(p')+\gamma(k')$. The [spinor-QED Feynman rules](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S6.html#SS5) give one factor of $e$ per electron–photon vertex. At tree level the electron absorbs the incident photon and emits the outgoing photon, in either order **along the electron line**. Both diagrams have two vertices: add their amplitudes at order $e^2$, then square. The leading cross section is order $e^4$, or $\alpha^2$ with $\alpha=e^2/(4\pi)$. “Second order” here counts powers of the charge in the amplitude, not two loops. The two diagrams are not distinguishable outcomes whose probabilities can be added.

## 3. Worked capstone: change just the incoming polarization

- [Gauge cancellation in the lowest-order Compton amplitude](compton-gauge-cancellation.md)

The momenta in that article count both photons as absorbed: $p_1=p$, $p_2=p'$, $q_1=k$, $q_2=-k'$. Thus $p+k=p'+k'$. Take future-directed external momenta with $p^2=p'^2=m^2$, $m>0$, and $k^2=k'^2=0$ with positive photon energies. Write $\not a=\gamma^\mu a_\mu$, with $\{\gamma^\mu,\gamma^\nu\}=2\eta^{\mu\nu}I$. The spinors satisfy $(\not p-m)u(p)=0$, $\bar u(p')(\not p'-m)=0$, where $\bar u=u^\dagger\gamma^0$. Use $e_1=\epsilon$ for the incoming polarization and $e_2=\epsilon'^{*}$ for the outgoing one, with $k\cdot\epsilon=k'\cdot\epsilon'=0$. A normalized physical representative has $\epsilon^*\cdot\epsilon=-1$, not $+1$.

Write $D(P)=\not P-mI$ and $S(P)=D(P)^{-1}$. Both internal inverses exist here: $(p+k)^2-m^2=2p\cdot k>0$ and $(p-k')^2-m^2=-2p\cdot k'<0$. Do **not** invert $D(p)$ or $D(p')$ on an external leg. In the notation of the Atlas page, suppress the common coupling and phase. Set $\epsilon=k$ in the two terms, leaving the outgoing polarization fixed:

1. In the first ordering, $\not k=D(p+k)-D(p)$, hence $S(p+k)\not k\,u(p)=u(p)$. Its contribution is $+B$, where $B=\bar u(p')\not{\epsilon}'^{*}u(p)$.
2. In the second, $p-k'=p'-k$, so $\not k=D(p')-D(p-k')$. Thus $\bar u(p')\not k S(p-k')=-\bar u(p')$ and this ordering contributes $-B$.

The Ward contraction is $B-B=0$ **between external spinors**, for each spin pair before averaging. The amplitude is linear in the incoming polarization. Therefore $\mathcal M(\epsilon+\lambda k,\epsilon'^{*})-\mathcal M(\epsilon,\epsilon'^{*})=\lambda(B-B)=0$ in the same stripped convention, for any complex $\lambda$. Because $k^2=k\cdot\epsilon=0$, the shift preserves transversality and normalization. It does not make the physical transverse amplitude vanish. Compare [Tong, §6.6, “Compton Scattering,” Eq. (6.586) and the lines after it](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S6.html#SS6.SSSx4).

**What fails with one diagram?** The shift of the first is $\lambda B$, not zero in general. For a concrete check use mass units $m=1$, the Dirac basis, $p=(1,0,0,0)$, $k=(1,0,0,1)$ and $k'=(1/2,1/2,0,0)$. Then $p'=(3/2,-1/2,0,1)$. Choose $\epsilon'=(0,0,0,1)$, transverse to $k'$. Convenient unnormalized spin-up columns are $u(p)=(1,0,0,0)^T$ and $u(p')=(1,0,2/5,-1/5)^T$. Since $\not{\epsilon}'=-\gamma^3$, $B=-2/5$: dropping the second ordering leaves a nonzero gauge variation, while the second supplies $+2/5$. The arbitrary spinor normalization is harmless for this cancellation, not a convention for computing an absolute rate.

## 4. Read off the observable

- [Unpolarized Klein–Nishina differential cross section](klein-nishina-differential-cross-section.md)

At the same right-angle kinematics, the outgoing photon has half the incoming energy. The predicted rate per unit incident flux, per electron and per solid angle is $3r_e^2/16$, versus $r_e^2/2$ at the same angle in the low-energy Thomson limit. The Ward identity is a consistency test, not a derivation of that magnitude. To get the rate one must sum the two amplitudes, average and sum the physical states, and include flux and phase space. Actual counts also depend on the target, incident flux and detector acceptance; no measurement is inferred here.

This fixed-order cancellation is neither an all-orders Ward identity nor a nonperturbative construction of QED.

## Further reading

For Feynman’s papers and their locators, use the [Feynman QED/QCD guide](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/physics-feynman-qed-qcd.md). The other fixed-order topics in this folder are:

- [Feynman's positive-frequency delta function](feynman-delta-plus-function.md)
- [Feynman's pole prescription sends positive energies forward and negative energies backward in time](feynman-pole-prescription.md)
- [Second-order electron mass shift with Feynman's relativistic convergence factor](second-order-electron-mass-shift.md)
- [Principal-value and positive-frequency forms of Feynman's δ₊](feynman-positive-frequency-delta.md)
