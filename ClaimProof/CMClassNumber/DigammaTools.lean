module

/-
Copyright 2026 Touko Ursin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import ClaimProof.CMClassNumber.DigammaTools.Basic
public import ClaimProof.CMClassNumber.DigammaTools.Sharp
public import ClaimProof.CMClassNumber.DigammaTools.Stirling
public import ClaimProof.CMClassNumber.DigammaTools.Values

@[expose] public section

/-!
# Digamma toolkit (umbrella file)

* `DigammaTools/Basic.lean`: `dg_add_one`, `dg_add_nat`, `dg_monotoneOn`, `dg_le_log`,
  `log_sub_inv_le_dg`, `hasDerivAt_log_Gamma`, `log_Gamma_sub_le`, `le_log_Gamma_sub`,
  `dg_one`, `dg_one_half`, `dg_lower`, `dg_upper`, `log_Gamma_add_one`.
* `DigammaTools/Sharp.lean`: `dg_le_log_sub`, `log_sub_le_dg`, `dg_le_log_sub'`, shifted
  forms `dg_lower'`, `dg_upper'`, `dg_upper''`, and Padé bounds for `log`
  (`log_one_add_le_pade`, `pade_le_log_one_add`, `log_sub_log_le_pade`, `pade_le_log_sub_log`).
* `DigammaTools/Stirling.lean`: `log_Gamma_add_nat`, special values, Stirling bounds for
  `log Γ`, numeric bounds for `log π`, `log (2π)`, `γ`.
* `DigammaTools/Values.lean`: logs of `7, 11, 13, 29, 37`; enclosures of `dg` at
  `101/100, 5/8, 21/40, 3/5, 9/16` and of `log Γ` at `101/100, 5/8`.
-/
