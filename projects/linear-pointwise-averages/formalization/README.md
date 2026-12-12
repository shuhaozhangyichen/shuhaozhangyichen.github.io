# Formal verification in Lean 4

**[Pointwise convergence of linear multiple ergodic averages for one transformation](https://shuhaozhangyichen.github.io/papers/linear-pointwise-averages.pdf)**

Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao and Shuhao Zhang

[中文说明](README.zh-CN.md) · [Proofs](LinearPointwiseFull/MainTheorem.lean) · [Axiom lists](checks/full_certificate.log) · [Verification report](checks/verification_status.json) · [Source files](LinearPointwiseFull/)

**Lean 4.35.0 verifies the two bounded-input conclusions of Theorem 1.1 for invertible transformations and the characteristic factor formula (1.3) of Theorem 1.2.** These proofs are relative to [registered external axioms](EXTERNAL_INPUTS.json). Convergence uses 11 published statements. The weak-mixing limit and (1.3) each use 9.

| Result in the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Theorem 1.1, almost-everywhere convergence | [`FullPointwiseStatement`](LinearPointwiseFull/MainStatement.lean#L75-L79) | [`mainTheorem`](LinearPointwiseFull/MainTheorem.lean) |
| Formula (1.2), weak-mixing limit | [`WeakMixingLimitStatement`](LinearPointwiseFull/MainStatement.lean#L88-L95) | [`weakMixingLimit`](LinearPointwiseFull/MainTheorem.lean) |
| Theorem 1.2, formula (1.3) | [Characteristic factor and maximality](checks/FullCertificate.lean) | [`distalCharacteristicFactor`](LinearPointwiseFull/DistalCharacteristic.lean) |

The paper also treats general $L^{p_i}$ inputs with $\sum_i 1/p_i\le 1$ and noninvertible transformations with nonnegative powers. These extensions lie outside the two Lean statements.

## Exact hypotheses and conclusions

Let $(X,\mathcal B,\mu)$ be a probability space and $T$ an invertible measure-preserving transformation with measurable inverse. Fix integers $a_1,\ldots,a_d$ and complex functions $f_j\in L^\infty(\mu)$. The [average in Lean](LinearPointwiseFull/MainStatement.lean#L57-L61) is

$$
A_N(x)=\frac{1}{N}\sum_{n=1}^{N}\prod_{j=1}^{d} f_j(T^{a_j n}x).
$$

**Convergence.** For $\mu$-almost every $x$, the sequence $A_N(x)$ converges as $N$ runs through all positive integers. The integers $a_j$ may be negative, zero or repeated. The formal statement also allows the empty product. Neither ergodicity nor a standard Borel hypothesis is required. The exceptional set may depend on the functions and powers.

**Weak mixing.** If $T\times T$ is ergodic for $\mu\otimes\mu$ and the $a_j$ are pairwise distinct and nonzero, then

$$
\lim_{N\to\infty} A_N(x)=\prod_{j=1}^{d}\int_X f_j\,d\mu
\qquad\text{for }\mu\text{-almost every }x.
$$

## Theorem 1.2 and the two conclusions

On an ergodic standard Borel system, [the proof of (1.3)](LinearPointwiseFull/DistalCharacteristic.lean) chooses a single distal factor $\mathcal D$ before quantifying over all finite tuples of distinct nonzero powers and complex essentially bounded inputs. It proves

$$
 A_N(f_1,\ldots,f_d)-A_N(\mathbb E(f_1\mid\mathcal D),\ldots,\mathbb E(f_d\mid\mathcal D))
 \longrightarrow 0\quad\mu\text{-a.e.}
$$

The same file proves maximality modulo null sets for real $L^2$ functions on distal factors. The [convergence proof](LinearPointwiseFull/MainTheorem.lean) applies Donoso–Sun on the factor. Under weak mixing [the conditional expectations equal the integrals](LinearPointwiseFull/WeakMixingDistal.lean), which gives (1.2) directly.

Both proofs use the finite maxima of Section 4, the sampling estimate of Section 6 and the residue decomposition of Section 7. Lean uses induction on conditional rank bounds, constructs selected limits using a suspension flow and integrates over the phase. The [proof guide](../MANUSCRIPT_MAPPING.md) identifies the remaining differences from the discrete argument.

## How to read the verification records

[FullCertificate.lean](checks/FullCertificate.lean) checks the [two original statements](LinearPointwiseFull/MainStatement.lean), (1.3) and maximality. [ProofRoute.lean](checks/ProofRoute.lean) follows references in compiled proof bodies. Its [output](checks/proof_route.log) records the steps used by both final proofs. Neither proof requires the Jackson approximation theorem or Bergelson’s weak-mixing $L^2$ theorem.

The [full report](checks/verification_status.json) records `complete_relative_to_published_inputs`. The [dependency table](audit/dependency_audit_20261212.md) and [axiom lists](checks/full_certificate.log) identify the external statements used. Their proofs and the correspondence with each cited source require separate review. See the source notes on [distal extensions and joinings](checks/DISTAL_DISJOINTNESS_SOURCE_REVIEW.md) and [nonergodic distal systems](checks/DISTAL_CLOSURE_SOURCE_REVIEW.md).

The [auxiliary report](checks/auxiliary_status.json) covers 240 modules, 2,085 named public declarations and 2,086 axiom checks. The source check found no `sorry`, `admit`, `sorryAx`, `native_decide` or unregistered axiom. The only logical axioms used are `propext`, `Classical.choice` and `Quot.sound`.

The pointwise theorem for two commuting transformations by Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková and Christoph Thiele is imported with its [Lean proof](https://github.com/roos-j/lean-twocommuting/blob/2c01a4079a79bf59dd7c32906d2544c63aef011e/TwoCommuting/Theorems.lean). Its [axiom list](checks/twocommuting_axioms.log) contains only the three logical axioms above.

## Reproduce the checks

Use the [pinned environment](ENVIRONMENT.md) and keep `lake-manifest.json` unchanged. From the repository root, run

```sh
cd projects/linear-pointwise-averages/formalization
lake exe cache get
python3 tools/sync_auxiliary.py --check
python3 tools/verify_auxiliary.py
python3 tools/verify_full.py
```

The final command should exit with code `0` and report `complete_relative_to_published_inputs`. The optional `--foundational` mode rejects all external mathematical axioms, including the 13 registered here. [GitHub Actions](https://github.com/shuhaozhangyichen/shuhaozhangyichen.github.io/actions/workflows/linear-pointwise-formalization.yml) shows the check results for each tested commit.

The Lean 4 formalization was developed with AI assistance.
