# Published input B1987

Source: V. Bergelson, *Weakly mixing PET*, Ergodic Theory and Dynamical Systems 7(3) (1987), 337–349, [DOI](https://doi.org/10.1017/S0143385700004090).

The [publisher PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2E7EE4B1AD5ECBA6F592CFE3476B1CC4/S0143385700004090a.pdf/weakly-mixing-pet.pdf) was checked on 12 December 2026. Theorem 1.2 is on printed p.337. The exact distinct, nonzero, signed-linear case is explicitly stated as (i) on p.340, with the accompanying remark explaining negative powers. Section 3 gives its uniform version in (3.1)_k.

The registered specialization asserts only L² convergence of the actual averages, with indices from 1 to N, to the product of the integrals. Weak mixing uses the standard equivalent definition that the Cartesian square is ergodic. Complex functions follow by finite real/imaginary expansion; the paper discusses this scalar convention on p.340. The empty tuple is handled by existing proved Lean code, not the external input.

`WeakMixingIdentification.weakMixingLimit_of_fullPointwise` uses the L² input to extract a subsequence converging almost everywhere, then identifies a separately supplied full-sequence pointwise limit by uniqueness. Its `FullPointwiseStatement X` argument is explicit. Neither full target is proved by this implication alone.

This input is an external published axiom under the author's existing policy. Its proof has not been formalized. The main pointwise theorem is not included in it.
