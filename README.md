# port-brauer-siegel

Unconditional number-field case of Tsfasman–Vlăduţ, *Infinite global fields and the generalized
Brauer–Siegel theorem* (Moscow Math. J. 2 (2002), arXiv:math/0205129):

* **GRH Theorem 3.1 (Basic Inequality)**, stated as `BrauerSiegel.basicInequality_of_zetaGRH`:
  for an asymptotically exact family of number fields `K_j`,
  `∑_q φ_q log q/(√q − 1) + φ_ℝ (log 2√(2π) + π/4 + γ/2) + φ_ℂ (log 8π + γ) ≤ 1`.
* **GRH Theorem 7.2 (generalized Brauer–Siegel theorem)**, stated as
  `BrauerSiegel.brauerSiegel_of_zetaGRH`: for an asymptotically exact family of number fields,
  `∑_q φ_q log(q/(q − 1))` converges, and
  `log(h_j R_j)/g_j → 1 + ∑_q φ_q log(q/(q − 1)) − φ_ℝ log 2 − φ_ℂ log 2π`,
  `log κ_j/g_j → ∑_q φ_q log(q/(q − 1))`,
  where `h_j`, `R_j`, `κ_j`, `g_j` are the class number, regulator, Dedekind zeta residue at `1`
  and genus `log √|d_{K_j}|`.

Neither theorem assumes GRH: the hypothesis is discharged in `ClaimProof`.

## Provenance and how GRH is discharged

Ported from `ToukoUrsin/brauer-siegel` at commit
`1fd7834615742c599d576a130afccbb8d48c291d` (author Touko Ursin, Apache-2.0). Its conditional
library is vendored under `ClaimProof/` (`BrauerSiegel/`, `CMClassNumber/`, `Odlyzko/`) together
with the import closure of `DedekindZetaZeroFree` at commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (Apache-2.0); imports were re-rooted to
`ClaimProof.*`, every file starts with `module` and `@[expose] public section`, and the upstream
licences and notices are kept as `ClaimProof/LICENSE-brauer-siegel`,
`ClaimProof/NOTICE-brauer-siegel` and `ClaimProof/LICENSE-dedekind-zeta-zero-free`.

The upstream project had two axioms in `BrauerSiegel/Upstream.lean` stating GRH for the
pole-removed Dedekind zeta function of totally real and CM fields. They are removed. In their
place `ClaimProof/CMClassNumber/ERH.lean` proves the full nonvanishing statement
`CMClassNumber.zetaGRH_all` (and restates the two upstream axiom names as theorems):

* for `Re s > 1` it follows from the Euler product;
* for `0 < Re s < 1` and `Re s ≠ 1/2` it follows from
  `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`, the OAI proof of ERH
  (`OAI.NumberTheory.ExtendedRiemannHypothesis` is imported only by `ClaimProof`);
* on the line `Re s = 1` and in particular at `s = 1` it follows from the Euler product and the
  classical `3 + 4 cos θ + cos 2θ ≥ 0` argument, formalized in the same file.

`ClaimProof/BrauerSiegel/Main.lean` drops the `hGRH` argument from
`basicInequality_of_zetaGRH` and `brauerSiegel_of_zetaGRH`, supplying `zetaGRH_all` internally.
The remaining upstream theorems are unchanged. The only axioms used by the two challenge
theorems are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

The conditional argument is ported from https://github.com/ToukoUrsin/brauer-siegel at commit 1fd7834615742c599d576a130afccbb8d48c291d. The conditional library (BrauerSiegel/, CMClassNumber/, Odlyzko/; Touko Ursin, Apache-2.0) is vendored, together with 63 files of AxiomMath/DedekindZetaZeroFree at commit 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4 (Apache-2.0). The source repository's NOTICE says that part of BrauerSiegel/Upstream.lean is copied from AxiomMath/erh-totally-real at commit c578e9b1b80b7d649bde82eb8f0ff02d176ae301, and that repository's own notice credits Anthropic's GRH proof, a rewriting of Levent Alpoge's. Compared with those commits, ignoring module headers and imports, all 63 DedekindZetaZeroFree files and 52 of the 59 files from brauer-siegel are identical. Changes: the two GRH axioms in Upstream.lean were removed; the GRH hypothesis was dropped from the theorems in BrauerSiegel/Main.lean; a section on the complex logarithmic derivative series was added to Odlyzko/NumberField/ZetaLogDeriv.lean; the other changes only move one definition and remove #print axioms commands and section headers. The file CMClassNumber/ERH.lean is new: it derives the GRH statement needed from the ERH proof in the markprizmic1-source/artin-lean dependency, the Euler product and the 3-4-1 argument on the line Re s = 1. Some comments kept from the source, and its NOTICE, still call GRH an axiom; that describes the source repository, not this proof. Its licence and notices are in `ClaimProof/`.
