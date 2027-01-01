# Gyromagnetic ratio and magnetization-induced rotation

For point charges sharing one charge-to-mass ratio $\gamma$, the magnetic moment is $\gamma/2$ times the angular momentum. So for nonzero $\gamma$ and orbital carriers, in a body free of external torque, with no angular momentum stored in the electromagnetic field, a change $\Delta\mu$ in the carriers' moment along an axis changes the axial angular momentum of the lattice by $-(2/\gamma)\Delta\mu$.

**Identity.** Let finitely many point particles $i$ have masses $m_i>0$, charges $q_i$, and $C^1$ trajectories $r_i(t)\in\mathbb R^3$ with velocities $v_i=\dot r_i$, and suppose $q_i=\gamma m_i$ for one real $\gamma$ and all $i$. Define, about the origin, the orbital angular momentum and the (nonrelativistic) magnetic dipole moment

$$L=\sum_i m_i\,r_i\times v_i,\qquad \mu=\frac12\sum_i q_i\,r_i\times v_i .$$

Then $\mu(t)=\tfrac\gamma2L(t)$ for all $t$.

**Rotation.** Suppose $\gamma\ne0$ and a body consists of such carriers, whose angular momentum is exactly the orbital $L$ above, and of the remaining matter (the lattice) with angular momentum $L_{\mathrm{lat}}$. Let $\hat e$ be a unit vector and suppose $\hat e\cdot(L+L_{\mathrm{lat}})$ is the same at times $t_0<t_1$ (no external torque about $\hat e$, and no angular momentum stored in the electromagnetic field). Then, with $\Delta f=f(t_1)-f(t_0)$,

$$\hat e\cdot\Delta L_{\mathrm{lat}}=-\frac2\gamma\,\hat e\cdot\Delta\mu .$$

For electrons, $\gamma=-e/m_e$ and $\hat e\cdot\Delta L_{\mathrm{lat}}=(2m_e/e)\,\hat e\cdot\Delta\mu$.

## Expansion

The moment $\mu$ is the magnetic dipole moment $\tfrac12\int r\times J\,d^3r$ of the current density $J=\sum_iq_iv_i\,\delta(r-r_i)$ (Tong, eq. (3.24)), and the identity is termwise: $\tfrac12q_i\,r_i\times v_i=\tfrac\gamma2m_i\,r_i\times v_i$. For the rotation, $\hat e\cdot\Delta L_{\mathrm{lat}}=-\hat e\cdot\Delta L=-\tfrac2\gamma\hat e\cdot\Delta\mu$. The identity holds about any origin used for both sides. Reversing the axial magnetization of a suspended iron cylinder, which gives a nonzero change of the axial moment, must therefore twist it. Einstein and de Haas built this experiment in 1915 to test Ampère's hypothesis that magnetization is carried by orbiting charges, and reported agreement with the orbital ratio $2m_e/e$; later measurements gave about half of it, $m_e/e$, the signature of electron spin. Frenkel recounts the measurements; San Miguel and Pallandre, describing a surviving version of the apparatus, give the same account in an openly readable form (reported value $g=1$, later value $g\approx2$). The spin correction is the factor $g\approx2$ in $\mu=g\tfrac\gamma2S$ (Tong, Section 3.4.3); for magnetization carried by spins, if $g\gamma\ne0$ and the axial component $\hat e\cdot(S+L_{\mathrm{lat}})$ of spin plus lattice angular momentum is conserved, the predicted rotation is $\hat e\cdot\Delta L_{\mathrm{lat}}=-\tfrac2{g\gamma}\hat e\cdot\Delta\mu$, which this classical page does not derive.

## Sources

- A. Einstein and W. J. de Haas, Experimenteller Nachweis der Ampèreschen Molekularströme, *Verhandlungen der Deutschen Physikalischen Gesellschaft* 17 (1915) 152–170. English translation: Experimental Proof of Ampère's Molecular Currents (1915), in D. K. Buchwald and T. Sauer (eds.), *The Essential Einstein: Scientific Writings*, Princeton University Press (2025) 198–202, [doi:10.1515/9780691272184-014](https://doi.org/10.1515/9780691272184-014).
- A. San Miguel and B. Pallandre, Revisiting the Einstein–de Haas experiment: the Ampère Museum's hidden treasure, [arXiv:2505.07826v1](https://arxiv.org/abs/2505.07826v1).
- D. Tong, *Electromagnetism*, University of Cambridge lecture notes (Lent Term 2015), [online](https://www.damtp.cam.ac.uk/user/tong/em.html), Section 3.3.2, eq. (3.24) (the dipole moment of a current distribution), and Section 3.4.3 (the g-factor of the electron spin).
- V. Ya. Frenkel, On the history of the Einstein–de Haas effect, *Soviet Physics Uspekhi* 22 (1979) 580–587, [doi:10.1070/PU1979v022n07ABEH005587](https://doi.org/10.1070/PU1979v022n07ABEH005587).
