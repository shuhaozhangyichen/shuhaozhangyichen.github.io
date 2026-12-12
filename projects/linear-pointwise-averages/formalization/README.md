# Formal verification in Lean 4

**[Pointwise convergence of linear multiple ergodic averages for one transformation](https://shuhaozhangyichen.github.io/papers/linear-pointwise-averages.pdf)**

Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao and Shuhao Zhang

[中文说明](README.zh-CN.md) · [Proofs](LinearPointwiseFull/MainTheorem.lean#L26-L34) · [Axiom lists](checks/full_certificate.log) · [Verification report](checks/verification_status.json) · [Source files](LinearPointwiseFull/)

**Lean 4.35.0 checked two conclusions of Theorem 1.1 for invertible transformations and essentially bounded functions.** The convergence proof uses 12 published statements as explicit axioms. Identifying the weak-mixing limit uses the same 12 plus Bergelson’s $L^2$ theorem. The [registry](EXTERNAL_INPUTS.json) gives their precise hypotheses and sources.

| Result in the paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Theorem 1.1, almost-everywhere convergence | [`FullPointwiseStatement`](LinearPointwiseFull/MainStatement.lean#L75-L79) | [`mainTheorem`](LinearPointwiseFull/MainTheorem.lean#L26-L29) |
| Formula (1.2), weak-mixing limit | [`WeakMixingLimitStatement`](LinearPointwiseFull/MainStatement.lean#L88-L95) | [`weakMixingLimit`](LinearPointwiseFull/MainTheorem.lean#L33-L34) |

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

The additional axiom is [Bergelson's weak-mixing theorem](LinearPointwiseFull/ExternalPublished.lean#L134). From $L^2$ convergence, the [Lean proof](LinearPointwiseFull/WeakMixingIdentification.lean#L24-L55) extracts a subsequence converging almost everywhere to the product of integrals. The full sequence already converges by `mainTheorem`, so the two limits agree.

## Relation to Theorem 1.2

The pointwise reduction to a distal factor enters the proof of convergence. For an ergodic standard system, consider a [distal factor](LinearPointwiseFull/DistalModel.lean#L119-L134) $\mathcal D$ over which the extension is relatively weakly mixing. For distinct nonzero powers and measurable real functions $|r_j|\le 1$, the [centered theorem](LinearPointwiseFull/CenteredPointwise.lean#L23-L39) gives

$$
\mathbb E(r_j\mid\mathcal D)=0\ \text{for some }j
\quad\Longrightarrow\quad
A_N(r_1,\ldots,r_d)\longrightarrow 0\quad\mu\text{-a.e.}
$$

[Multilinearity](LinearPointwiseFull/CenteredPointwiseReduction.lean#L76-L100) gives (1.3) for these functions. The [proof of convergence](LinearPointwiseFull/CenteredPointwiseReduction.lean#L131-L144) uses this special case. The full statement of Theorem 1.2 is outside the two final checks.

Sections 4–7 of the paper use finite maxima and residue classes. The Lean argument uses [finite-rank projections](LinearPointwiseFull/LowRankProjection.lean) and a [suspension flow](LinearPointwiseFull/InitialSuspension.lean). The [proof guide](../MANUSCRIPT_MAPPING.md) identifies the corresponding modules.

## How to read the verification records

1. [`MainStatement.lean`](LinearPointwiseFull/MainStatement.lean) fixes the propositions. Its comments describe the goals when they were defined. [`MainTheorem.lean`](LinearPointwiseFull/MainTheorem.lean#L26-L34) supplies the proofs.
2. [`FullCertificate.lean`](checks/FullCertificate.lean#L11-L20) checks both proofs against those exact propositions and runs `#print axioms`. The [output](checks/full_certificate.log) lists every axiom used transitively. Besides the registered mathematical statements, the lists contain `propext`, `Classical.choice` and `Quot.sound`.
3. The [full report](checks/verification_status.json) dated 12 December 2026 records `complete_relative_to_published_inputs`. This means Lean checked the deductions from the [declared mathematical axioms](LinearPointwiseFull/ExternalPublished.lean). Their proofs and the correspondence of each declaration with its cited source require separate verification. The [dependency table](audit/dependency_audit_20261212.md) shows which axioms each proof uses. See also the source notes on [distal extensions and joinings](checks/DISTAL_DISJOINTNESS_SOURCE_REVIEW.md) and [nonergodic distal systems](checks/DISTAL_CLOSURE_SOURCE_REVIEW.md).

The [auxiliary report](checks/auxiliary_status.json) covers 228 modules, 1,992 named public declarations and 1,993 axiom checks. Its `main_theorem_claimed: false` field describes the scope of that preliminary check. The two final results are recorded separately in the full report. The source check found no `sorry`, `admit`, `sorryAx`, `native_decide` or unregistered axiom.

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
