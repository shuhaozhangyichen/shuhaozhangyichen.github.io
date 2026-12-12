# Spectral input audit

Primary source: Friedrich Philipp, *Bessel orbits of normal operators*, JMAA 448 (2017), 767–785, [DOI](https://doi.org/10.1016/j.jmaa.2016.11.009), [author version v3](https://arxiv.org/pdf/1605.07299).

The cyclic model uses the inverse of the isometric isomorphism in Lemma 7.5(ii) (printed p.19, proof p.20). Lemma 7.4 (pp.18–19) identifies its range with the closed bilateral orbit span. The multiplication/intertwining statement is the unitary specialization of the spectral calculus used in Section 2 and formulas (4.1)–(4.2). `AddCircle 1` parametrizes the unit circle; the Koopman operator is the actual composition operator on L².

The second input is Theorem 3.2, implication (iii) to (ii), using Proposition 2.1 to express the Bessel bound by finite synthesis. Arc length is normalized to mass one on p.3. The constant remains `C>0`.

Neither declaration includes a Lebesgue split, RN cutoff, real-valued projection, conditional estimate, joining, or manuscript conclusion. Those consequences require separate Lean proofs. Both declarations are isolated in ExternalPublished.lean and fingerprinted in EXTERNAL_INPUTS.json. Their dependencies remain explicit; the manuscript-specific consequences require separate Lean proofs.
