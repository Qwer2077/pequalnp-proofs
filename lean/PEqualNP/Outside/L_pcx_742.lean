import PEqualNP.Outside.L_clb_081
import PEqualNP.Defs.ProofComplexity
import Mathlib.Combinatorics.SetFamily.LYM

namespace PEqualNP.Outside.L_pcx_742_aux

open PEqualNP.ProofComplexity

def mapClause {U V : Type} [DecidableEq V] (f : U → V) (C : Clause U) : Clause V :=
  C.image (fun l => (f l.1, l.2))

lemma card_mapClause_le {U V : Type} [DecidableEq V] (f : U → V) (C : Clause U) :
    (mapClause f C).card ≤ C.card :=
  Finset.card_image_le

lemma clauseSat_mapClause {U V : Type} [DecidableEq V] (f : U → V) (a : V → Bool) (C : Clause U) :
    ClauseSat a (mapClause f C) ↔ ClauseSat (a ∘ f) C := by
  constructor
  · rintro ⟨l, hl, hsat⟩
    rcases Finset.mem_image.mp hl with ⟨l0, hl0, rfl⟩
    exact ⟨l0, hl0, hsat⟩
  · rintro ⟨l0, hl0, hsat⟩
    exact ⟨(f l0.1, l0.2), Finset.mem_image.mpr ⟨l0, hl0, rfl⟩, hsat⟩

lemma satisfies_mapClause_image {U V : Type} [DecidableEq V]
    (f : U → V) (a : V → Bool) (F : Finset (Clause U)) :
    Satisfies a (↑(F.image (mapClause f)) : Set (Clause V)) ↔
      Satisfies (a ∘ f) (↑F : Set (Clause U)) := by
  constructor
  · intro h C hC
    have hmem : mapClause f C ∈ (↑(F.image (mapClause f)) : Set (Clause V)) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
    exact (clauseSat_mapClause f a C).mp (h _ hmem)
  · intro h C hC
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC) with ⟨C0, hC0, rfl⟩
    exact (clauseSat_mapClause f a C0).mpr (h C0 hC0)

def muxClauses {V : Type} [DecidableEq V] (s t f y : V) : Finset (Clause V) :=
  { {(s, false), (t, false), (y, true)},
    {(s, false), (t, true),  (y, false)},
    {(s, true),  (f, false), (y, true)},
    {(s, true),  (f, true),  (y, false)} }

lemma card_triple_le {α : Type} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))

lemma muxClauses_card_le {V : Type} [DecidableEq V] (s t f y : V) :
    ∀ C ∈ muxClauses s t f y, C.card ≤ 3 := by
  intro C hC
  simp only [muxClauses, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl <;> exact card_triple_le _ _ _

lemma satisfies_muxClauses_iff {V : Type} [DecidableEq V] (a : V → Bool) (s t f y : V) :
    Satisfies a (↑(muxClauses s t f y) : Set (Clause V)) ↔
      a y = if a s then a t else a f := by
  simp only [Satisfies, Finset.mem_coe, muxClauses, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, ClauseSat, exists_eq_or_imp]
  cases hs : a s <;> cases ht : a t <;> cases hf : a f <;> cases hy : a y <;> simp [hy]

def eqClauses {V : Type} [DecidableEq V] (x y : V) : Finset (Clause V) :=
  { {(x, false), (y, true)}, {(x, true), (y, false)} }

lemma eqClauses_card_le {V : Type} [DecidableEq V] (x y : V) :
    ∀ C ∈ eqClauses x y, C.card ≤ 3 := by
  intro C hC
  simp only [eqClauses, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (by simp)

lemma satisfies_eqClauses_iff {V : Type} [DecidableEq V] (a : V → Bool) (x y : V) :
    Satisfies a (↑(eqClauses x y) : Set (Clause V)) ↔ a x = a y := by
  simp only [Satisfies, Finset.mem_coe, eqClauses, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, ClauseSat, exists_eq_or_imp]
  cases hx : a x <;> cases hy : a y <;> simp [hy]

def extendBit {k : ℕ} (x : Fin k → Bool) (b : Bool) (i : Fin (k + 1)) : Bool :=
  if h : i.val < k then x ⟨i.val, h⟩ else b

lemma extendBit_restrict {k : ℕ} (x : Fin (k + 1) → Bool) :
    extendBit (fun i : Fin k => x i.castSucc) (x (Fin.last k)) = x := by
  funext i
  unfold extendBit
  by_cases h : i.val < k
  · simp [h, Fin.castSucc]
  · simp only [h, ↓reduceDIte]
    have hi : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
    rw [hi]

lemma exists_3cnf_eval : ∀ (k B : ℕ) (out : (Fin k → Bool) → (Fin B → Bool)),
    ∃ (a : ℕ) (F : Finset (Clause (Fin k ⊕ Fin a))) (idx : Fin B → Fin a),
      (∀ C ∈ F, C.card ≤ 3) ∧
      (∀ x : Fin k → Bool, ∃ u : Fin a → Bool,
        Satisfies (Sum.elim x u) (↑F : Set _) ∧ ∀ j : Fin B, u (idx j) = out x j) ∧
      (∀ (x : Fin k → Bool) (u : Fin a → Bool),
        Satisfies (Sum.elim x u) (↑F : Set _) → ∀ j : Fin B, u (idx j) = out x j) := by
  intro k
  induction k with
  | zero =>
    intro B out
    refine ⟨B, Finset.univ.image (fun j : Fin B => ({(Sum.inr j, out Fin.elim0 j)} : Clause (Fin 0 ⊕ Fin B))),
      id, ?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨j, _, rfl⟩
      simp
    · intro x
      have hx : x = Fin.elim0 := funext (fun i => Fin.elim0 i)
      refine ⟨out Fin.elim0, ?_, fun j => by rw [hx]; rfl⟩
      intro C hC
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hC) with ⟨j, _, rfl⟩
      exact ⟨(Sum.inr j, out Fin.elim0 j), Finset.mem_singleton_self _, rfl⟩
    · intro x u hsat j
      have hx : x = Fin.elim0 := funext (fun i => Fin.elim0 i)
      have hmem : ({(Sum.inr j, out Fin.elim0 j)} : Clause (Fin 0 ⊕ Fin B)) ∈
          (↑(Finset.univ.image (fun j : Fin B => ({(Sum.inr j, out Fin.elim0 j)} : Clause (Fin 0 ⊕ Fin B)))) : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      rcases hsat _ hmem with ⟨l, hl, hval⟩
      rw [Finset.mem_singleton.mp hl] at hval
      rw [hx]
      exact hval
  | succ k ih =>
    intro B out
    let out' : (Fin k → Bool) → (Fin (B + B) → Bool) := fun x j =>
      if h : j.val < B then out (extendBit x false) ⟨j.val, h⟩
      else out (extendBit x true) ⟨j.val - B, by omega⟩
    obtain ⟨a, F0, idx', hcard0, hex0, hsound0⟩ := ih (B + B) out'
    let idx0 : Fin B → Fin a := fun j => idx' ⟨j.val, by omega⟩
    let idx1 : Fin B → Fin a := fun j => idx' ⟨B + j.val, by omega⟩
    let emb : Fin k ⊕ Fin a → Fin (k + 1) ⊕ Fin (a + B) :=
      Sum.elim (fun i => Sum.inl i.castSucc) (fun r => Sum.inr ⟨r.val, by omega⟩)
    let idxNew : Fin B → Fin (a + B) := fun j => ⟨a + j.val, by omega⟩
    let F_old : Finset (Clause (Fin (k + 1) ⊕ Fin (a + B))) := F0.image (mapClause emb)
    let F_mux : Finset (Clause (Fin (k + 1) ⊕ Fin (a + B))) :=
      Finset.univ.biUnion (fun j : Fin B =>
        muxClauses (Sum.inl (Fin.last k))
          (Sum.inr ⟨(idx1 j).val, by omega⟩)
          (Sum.inr ⟨(idx0 j).val, by omega⟩)
          (Sum.inr (idxNew j)))
    refine ⟨a + B, F_old ∪ F_mux, idxNew, ?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_union.mp hC with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨C0, hC0, rfl⟩
        exact (card_mapClause_le emb C0).trans (hcard0 C0 hC0)
      · rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
        exact muxClauses_card_le _ _ _ _ C hj
    · intro x
      let x' : Fin k → Bool := fun i => x i.castSucc
      obtain ⟨u0, hu0sat, hu0val⟩ := hex0 x'
      let u : Fin (a + B) → Bool := fun r =>
        if h : r.val < a then u0 ⟨r.val, h⟩ else out x ⟨r.val - a, by omega⟩
      have hcomp : Sum.elim x u ∘ emb = Sum.elim x' u0 := by
        funext v
        cases v with
        | inl i => rfl
        | inr r => simp [emb, u, r.isLt]
      have hsat_old : Satisfies (Sum.elim x u) (↑F_old : Set _) := by
        rw [satisfies_mapClause_image, hcomp]
        exact hu0sat
      have hsat_mux : Satisfies (Sum.elim x u) (↑F_mux : Set _) := by
        intro C hC
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hC) with ⟨j, _, hCj⟩
        have hmj : Satisfies (Sum.elim x u)
            (↑(muxClauses (Sum.inl (Fin.last k))
              (Sum.inr ⟨(idx1 j).val, by omega⟩)
              (Sum.inr ⟨(idx0 j).val, by omega⟩)
              (Sum.inr (idxNew j))) : Set _) := by
          rw [satisfies_muxClauses_iff]
          have hnew : u (idxNew j) = out x j := by
            simp only [u, idxNew]
            have hnot : ¬ (a + j.val < a) := by omega
            simp [hnot]
          have h0 : u ⟨(idx0 j).val, by omega⟩ = out (extendBit x' false) j := by
            have hlt : (idx0 j).val < a := (idx0 j).isLt
            simp only [u, hlt, ↓reduceDIte, Fin.eta]
            have hv := hu0val ⟨j.val, by omega⟩
            simpa [idx0, out', j.isLt] using hv
          have h1 : u ⟨(idx1 j).val, by omega⟩ = out (extendBit x' true) j := by
            have hlt : (idx1 j).val < a := (idx1 j).isLt
            simp only [u, hlt, ↓reduceDIte, Fin.eta]
            have hv := hu0val ⟨B + j.val, by omega⟩
            have hnot : ¬ (B + j.val < B) := by omega
            simpa [idx1, out', hnot] using hv
          simp only [Sum.elim_inl, Sum.elim_inr, hnew, h0, h1]
          have hext : extendBit x' (x (Fin.last k)) = x := extendBit_restrict x
          cases hlast : x (Fin.last k)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← hext, hlast]
          · simp only [↓reduceIte]
            rw [← hext, hlast]
        exact hmj C (Finset.mem_coe.mpr hCj)
      refine ⟨u, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hC) with h1 | h2
        · exact hsat_old C (Finset.mem_coe.mpr h1)
        · exact hsat_mux C (Finset.mem_coe.mpr h2)
      · intro j
        simp only [u, idxNew]
        have hnot : ¬ (a + j.val < a) := by omega
        simp [hnot]
    · intro x u hsat j
      let x' : Fin k → Bool := fun i => x i.castSucc
      let u0 : Fin a → Bool := fun r => u ⟨r.val, by omega⟩
      have hcomp : Sum.elim x u ∘ emb = Sum.elim x' u0 := by
        funext v
        cases v with
        | inl i => rfl
        | inr r => rfl
      have hsat_old : Satisfies (Sum.elim x' u0) (↑F0 : Set _) := by
        rw [← hcomp, ← satisfies_mapClause_image]
        intro C hC
        exact hsat C (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hC)))
      have h0 : u ⟨(idx0 j).val, by omega⟩ = out (extendBit x' false) j := by
        have hv := hsound0 x' u0 hsat_old ⟨j.val, by omega⟩
        simpa [u0, idx0, out', j.isLt] using hv
      have h1 : u ⟨(idx1 j).val, by omega⟩ = out (extendBit x' true) j := by
        have hv := hsound0 x' u0 hsat_old ⟨B + j.val, by omega⟩
        have hnot : ¬ (B + j.val < B) := by omega
        simpa [u0, idx1, out', hnot] using hv
      have hmj : Satisfies (Sum.elim x u)
          (↑(muxClauses (Sum.inl (Fin.last k))
            (Sum.inr ⟨(idx1 j).val, by omega⟩)
            (Sum.inr ⟨(idx0 j).val, by omega⟩)
            (Sum.inr (idxNew j))) : Set _) := by
        intro C hC
        exact hsat C (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_coe.mp hC⟩)))
      rw [satisfies_muxClauses_iff] at hmj
      simp only [Sum.elim_inl, Sum.elim_inr, h0, h1] at hmj
      rw [hmj]
      have hext : extendBit x' (x (Fin.last k)) = x := extendBit_restrict x
      cases hlast : x (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hext, hlast]
      · simp only [↓reduceIte]
        rw [← hext, hlast]

lemma exists_3cnf_split {α : Type} [Fintype α] [DecidableEq α] (shared bridges : ℕ)
    (outZ : (α → Bool) → (Fin shared → Bool))
    (outB : (α → Bool) → (Fin bridges → Bool)) :
    ∃ (a : ℕ) (F : Finset (Clause (α ⊕ (Fin shared ⊕ Fin a)))) (idxB : Fin bridges → Fin a),
      (∀ C ∈ F, C.card ≤ 3) ∧
      (∀ P : α → Bool, ∃ u : Fin a → Bool,
        Satisfies (Sum.elim P (Sum.elim (outZ P) u)) (↑F : Set _) ∧
        ∀ j : Fin bridges, u (idxB j) = outB P j) ∧
      (∀ (P : α → Bool) (z : Fin shared → Bool) (u : Fin a → Bool),
        Satisfies (Sum.elim P (Sum.elim z u)) (↑F : Set _) →
        z = outZ P ∧ ∀ j : Fin bridges, u (idxB j) = outB P j) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let out : (Fin (Fintype.card α) → Bool) → (Fin (shared + bridges) → Bool) := fun x j =>
    if h : j.val < shared then outZ (x ∘ e) ⟨j.val, h⟩
    else outB (x ∘ e) ⟨j.val - shared, by omega⟩
  obtain ⟨a, F0, idx, hcard0, hex0, hsound0⟩ := exists_3cnf_eval (Fintype.card α) (shared + bridges) out
  let mapV : Fin (Fintype.card α) ⊕ Fin a → α ⊕ (Fin shared ⊕ Fin a) :=
    Sum.elim (fun i => Sum.inl (e.symm i)) (fun r => Sum.inr (Sum.inr r))
  let idxZ : Fin shared → Fin a := fun i => idx ⟨i.val, by omega⟩
  let idxB : Fin bridges → Fin a := fun j => idx ⟨shared + j.val, by omega⟩
  let F_base : Finset (Clause (α ⊕ (Fin shared ⊕ Fin a))) := F0.image (mapClause mapV)
  let F_eq : Finset (Clause (α ⊕ (Fin shared ⊕ Fin a))) :=
    Finset.univ.biUnion (fun i : Fin shared =>
      eqClauses (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (idxZ i))))
  refine ⟨a, F_base ∪ F_eq, idxB, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨C0, hC0, rfl⟩
      exact (card_mapClause_le mapV C0).trans (hcard0 C0 hC0)
    · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩
      exact eqClauses_card_le _ _ C hi
  · intro P
    let x : Fin (Fintype.card α) → Bool := P ∘ e.symm
    have hxe : x ∘ e = P := by
      funext t
      simp [x]
    obtain ⟨u, husat, huval⟩ := hex0 x
    have hcomp : Sum.elim P (Sum.elim (outZ P) u) ∘ mapV = Sum.elim x u := by
      funext v
      cases v with
      | inl i => rfl
      | inr r => rfl
    refine ⟨u, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hC) with h1 | h2
      · have hsat_base : Satisfies (Sum.elim P (Sum.elim (outZ P) u)) (↑F_base : Set _) := by
          rw [satisfies_mapClause_image, hcomp]
          exact husat
        exact hsat_base C (Finset.mem_coe.mpr h1)
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hCi⟩
        have heqi : Satisfies (Sum.elim P (Sum.elim (outZ P) u))
            (↑(eqClauses (V := α ⊕ (Fin shared ⊕ Fin a)) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (idxZ i)))) : Set _) := by
          rw [satisfies_eqClauses_iff]
          simp only [Sum.elim_inr, Sum.elim_inl]
          have hv := huval ⟨i.val, by omega⟩
          have hres : u (idxZ i) = outZ P i := by
            simpa [idxZ, out, i.isLt, hxe] using hv
          exact hres.symm
        exact heqi C (Finset.mem_coe.mpr hCi)
    · intro j
      have hv := huval ⟨shared + j.val, by omega⟩
      have hnot : ¬ (shared + j.val < shared) := by omega
      simpa [idxB, out, hnot, hxe] using hv
  · intro P z u hsat
    let x : Fin (Fintype.card α) → Bool := P ∘ e.symm
    have hxe : x ∘ e = P := by
      funext t
      simp [x]
    have hcomp : Sum.elim P (Sum.elim z u) ∘ mapV = Sum.elim x u := by
      funext v
      cases v with
      | inl i => rfl
      | inr r => rfl
    have hsat0 : Satisfies (Sum.elim x u) (↑F0 : Set _) := by
      rw [← hcomp, ← satisfies_mapClause_image]
      intro C hC
      exact hsat C (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hC)))
    constructor
    · funext i
      have heqi : Satisfies (Sum.elim P (Sum.elim z u))
          (↑(eqClauses (V := α ⊕ (Fin shared ⊕ Fin a)) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (idxZ i)))) : Set _) := by
        intro C hC
        exact hsat C (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hC⟩)))
      rw [satisfies_eqClauses_iff] at heqi
      simp only [Sum.elim_inr, Sum.elim_inl] at heqi
      have hv := hsound0 x u hsat0 ⟨i.val, by omega⟩
      have hres : u (idxZ i) = outZ P i := by
        simpa [idxZ, out, i.isLt, hxe] using hv
      exact heqi.trans hres
    · intro j
      have hv := hsound0 x u hsat0 ⟨shared + j.val, by omega⟩
      have hnot : ¬ (shared + j.val < shared) := by omega
      simpa [idxB, out, hnot, hxe] using hv

end PEqualNP.Outside.L_pcx_742_aux

theorem PEqualNP.Outside.L_pcx_742 : (
∀ (d paddingLeft paddingRight : ℕ),
  let w := d + 1
  let D := 2 ^ w
  let L := (12 * w * D * (D + 2) + 1) * w
  let leftLen := L + paddingLeft
  let rightLen := L + paddingRight
  let n := leftLen + rightLen
  let pos := fun k : ℕ => (⟨k % n, Nat.mod_lt _ (Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos (12 * w * D * (D + 2))) (Nat.succ_pos d)) paddingLeft) rightLen)⟩ : Fin n)
  let Raw := fun len : ℕ => Fin len × (Fin (w + 1) → Bool)
  let oddCount := fun (P : Raw leftLen → Bool) (Q : Raw rightLen → Bool) =>
    let good := fun x : Fin n → Bool =>
      (∀ i : Fin leftLen, P (i, fun j => x (pos (i.val + j.val))) = true) ∧
      ∀ i : Fin rightLen, Q (i, fun j => x (pos (leftLen + i.val + j.val))) = true
    (Finset.univ.filter good).card.testBit 0
  ∀ (shared bridges : ℕ) (narrow : Bool),
    let V := fun size : ℕ => Sum (Raw leftLen) (Sum (Fin shared) (Fin size))
    (∃ (a b : ℕ)
       (F : Finset (PEqualNP.ProofComplexity.Clause (V a)))
       (G : Finset (PEqualNP.ProofComplexity.Clause (V b)))
       (C : Fin bridges → PEqualNP.ProofComplexity.Clause (V a))
       (E : Fin bridges → PEqualNP.ProofComplexity.Clause (V b)),
      (narrow = true →
        (∀ cl ∈ F, cl.card ≤ 3) ∧ (∀ cl ∈ G, cl.card ≤ 3) ∧
        ∀ i : Fin bridges, ∃ (j : Fin a) (k : Fin b),
          C i = {(Sum.inr (Sum.inr j), true)} ∧ E i = {(Sum.inr (Sum.inr k), true)}) ∧
      ∀ P Q : Raw leftLen → Bool,
        (∀ R : Raw rightLen → Bool, oddCount P R = oddCount Q R) ↔
        ∃ (z : Fin shared → Bool) (u : Fin a → Bool) (v : Fin b → Bool),
          let left := Sum.elim P (Sum.elim z u)
          let right := Sum.elim Q (Sum.elim z v)
          PEqualNP.ProofComplexity.Satisfies left (↑F : Set _) ∧
          PEqualNP.ProofComplexity.Satisfies right (↑G : Set _) ∧
          ∀ i : Fin bridges, PEqualNP.ProofComplexity.ClauseSat left (C i) ∨
            PEqualNP.ProofComplexity.ClauseSat right (E i)) ↔
    2 ^ (D * D) ≤ 2 ^ shared * Nat.choose bridges (bridges / 2)
) := by
  classical
  intro d paddingLeft paddingRight w D L leftLen rightLen n pos Raw oddCount shared bridges narrow V
  obtain ⟨first, _, hsurjF, _, _, hequiv, _⟩ := PEqualNP.Outside.L_clb_081 d paddingLeft paddingRight
  constructor
  · rintro ⟨a, b, F, G, C, E, _, hiff⟩
    have hsec : ∀ v : Fin (D * D) → Bool, ∃ P : Raw leftLen → Bool, first P = v := hsurjF
    let sec : (Fin (D * D) → Bool) → (Raw leftLen → Bool) := fun v => Classical.choose (hsec v)
    have hsec_spec : ∀ v, first (sec v) = v := fun v => Classical.choose_spec (hsec v)
    have hwit : ∀ v : Fin (D * D) → Bool,
        ∃ (z : Fin shared → Bool) (u : Fin a → Bool) (wb : Fin b → Bool),
          PEqualNP.ProofComplexity.Satisfies (Sum.elim (sec v) (Sum.elim z u)) (↑F : Set _) ∧
          PEqualNP.ProofComplexity.Satisfies (Sum.elim (sec v) (Sum.elim z wb)) (↑G : Set _) ∧
          ∀ i : Fin bridges,
            PEqualNP.ProofComplexity.ClauseSat (Sum.elim (sec v) (Sum.elim z u)) (C i) ∨
            PEqualNP.ProofComplexity.ClauseSat (Sum.elim (sec v) (Sum.elim z wb)) (E i) := by
      intro v
      exact (hiff (sec v) (sec v)).mp (fun _ => rfl)
    let Z : (Fin (D * D) → Bool) → (Fin shared → Bool) := fun v => Classical.choose (hwit v)
    let U : (Fin (D * D) → Bool) → (Fin a → Bool) := fun v =>
      Classical.choose (Classical.choose_spec (hwit v))
    let W : (Fin (D * D) → Bool) → (Fin b → Bool) := fun v =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hwit v)))
    have hspec : ∀ v,
        PEqualNP.ProofComplexity.Satisfies (Sum.elim (sec v) (Sum.elim (Z v) (U v))) (↑F : Set _) ∧
        PEqualNP.ProofComplexity.Satisfies (Sum.elim (sec v) (Sum.elim (Z v) (W v))) (↑G : Set _) ∧
        ∀ i : Fin bridges,
          PEqualNP.ProofComplexity.ClauseSat (Sum.elim (sec v) (Sum.elim (Z v) (U v))) (C i) ∨
          PEqualNP.ProofComplexity.ClauseSat (Sum.elim (sec v) (Sum.elim (Z v) (W v))) (E i) :=
      fun v => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwit v)))
    let A : (Fin (D * D) → Bool) → Finset (Fin bridges) := fun v =>
      Finset.univ.filter (fun i : Fin bridges =>
        PEqualNP.ProofComplexity.ClauseSat (Sum.elim (sec v) (Sum.elim (Z v) (U v))) (C i))
    have hkey : ∀ v1 v2 : Fin (D * D) → Bool, Z v1 = Z v2 → A v1 ⊆ A v2 → v1 = v2 := by
      intro v1 v2 hZ hsub
      have hpair : ∀ R : Raw rightLen → Bool, oddCount (sec v2) R = oddCount (sec v1) R := by
        apply (hiff (sec v2) (sec v1)).mpr
        refine ⟨Z v1, U v2, W v1, ?_, (hspec v1).2.1, ?_⟩
        · rw [hZ]
          exact (hspec v2).1
        · intro i
          by_cases hi : i ∈ A v1
          · left
            have hi2 : i ∈ A v2 := hsub hi
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
            rw [hZ]
            exact hi2
          · right
            rcases (hspec v1).2.2 i with hL | hR
            · exfalso
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hL⟩)
            · exact hR
      have hfeq : first (sec v2) = first (sec v1) := (hequiv (sec v2) (sec v1)).mpr hpair
      rw [hsec_spec v2, hsec_spec v1] at hfeq
      exact hfeq.symm
    have hsum : (Finset.univ : Finset (Fin (D * D) → Bool)).card =
        ∑ z : Fin shared → Bool, (Finset.univ.filter (fun v => Z v = z)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp
      · intro z1 _ z2 _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter] at hv1 hv2
        exact hne (hv1.2.symm.trans hv2.2)
    have hfiber : ∀ z : Fin shared → Bool,
        (Finset.univ.filter (fun v => Z v = z)).card ≤ Nat.choose bridges (bridges / 2) := by
      intro z
      let Sz := Finset.univ.filter (fun v : Fin (D * D) → Bool => Z v = z)
      let Az := Sz.image A
      have hinj : Set.InjOn A (↑Sz : Set (Fin (D * D) → Bool)) := by
        intro v1 hv1 v2 hv2 heqA
        simp only [Finset.mem_coe, Sz, Finset.mem_filter] at hv1 hv2
        exact hkey v1 v2 (hv1.2.trans hv2.2.symm) (by rw [heqA])
      have hcard_eq : Sz.card = Az.card := (Finset.card_image_of_injOn hinj).symm
      have hanti : IsAntichain (· ⊆ ·) (↑Az : Set (Finset (Fin bridges))) := by
        intro s1 hs1 s2 hs2 hne hsub
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hs1) with ⟨v1, hv1, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hs2) with ⟨v2, hv2, rfl⟩
        simp only [Sz, Finset.mem_filter] at hv1 hv2
        have hv : v1 = v2 := hkey v1 v2 (hv1.2.trans hv2.2.symm) hsub
        exact hne (congrArg A hv)
      have hsperner := hanti.sperner
      simp only [Fintype.card_fin] at hsperner
      rw [hcard_eq]
      exact hsperner
    have htot : (Finset.univ : Finset (Fin (D * D) → Bool)).card ≤
        ∑ _z : Fin shared → Bool, Nat.choose bridges (bridges / 2) := by
      rw [hsum]
      exact Finset.sum_le_sum (fun z _ => hfiber z)
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using htot
  · intro hbound
    let S_mid : Finset (Finset (Fin bridges)) :=
      Finset.powersetCard (bridges / 2) (Finset.univ : Finset (Fin bridges))
    have hcard_le :
        Fintype.card (Fin (D * D) → Bool) ≤
          Fintype.card ((Fin shared → Bool) × {s : Finset (Fin bridges) // s ∈ S_mid}) := by
      rw [Fintype.card_prod, Fintype.card_coe]
      simp only [S_mid, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      exact hbound
    obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hcard_le
    let outZ : (Raw leftLen → Bool) → (Fin shared → Bool) := fun P => (code (first P)).1
    let outC : (Raw leftLen → Bool) → (Fin bridges → Bool) := fun P j =>
      decide (j ∈ (code (first P)).2.1)
    let outE : (Raw leftLen → Bool) → (Fin bridges → Bool) := fun Q j =>
      decide (j ∉ (code (first Q)).2.1)
    obtain ⟨a, F, idxC, hFcard, hFex, hFsound⟩ :=
      PEqualNP.Outside.L_pcx_742_aux.exists_3cnf_split shared bridges outZ outC
    obtain ⟨b, G, idxE, hGcard, hGex, hGsound⟩ :=
      PEqualNP.Outside.L_pcx_742_aux.exists_3cnf_split shared bridges outZ outE
    let C : Fin bridges → PEqualNP.ProofComplexity.Clause (V a) :=
      fun j => {(Sum.inr (Sum.inr (idxC j)), true)}
    let E : Fin bridges → PEqualNP.ProofComplexity.Clause (V b) :=
      fun j => {(Sum.inr (Sum.inr (idxE j)), true)}
    refine ⟨a, b, F, G, C, E, ?_, ?_⟩
    · intro _
      exact ⟨hFcard, hGcard, fun j => ⟨idxC j, idxE j, rfl, rfl⟩⟩
    · intro P Q
      constructor
      · intro hodd
        have hfeq : first P = first Q := (hequiv P Q).mpr hodd
        obtain ⟨u, huSat, huVal⟩ := hFex P
        obtain ⟨v, hvSat, hvVal⟩ := hGex Q
        refine ⟨outZ P, u, v, huSat, ?_, ?_⟩
        · have hz : outZ P = outZ Q := by simp [outZ, hfeq]
          rw [hz]
          exact hvSat
        · intro j
          by_cases hj : j ∈ (code (first P)).2.1
          · left
            refine ⟨(Sum.inr (Sum.inr (idxC j)), true), Finset.mem_singleton_self _, ?_⟩
            simp [huVal j, outC, hj]
          · right
            refine ⟨(Sum.inr (Sum.inr (idxE j)), true), Finset.mem_singleton_self _, ?_⟩
            simp [hvVal j, outE, ← hfeq, hj]
      · rintro ⟨z, u, v, huSat, hvSat, hbr⟩
        obtain ⟨hzP, huVal⟩ := hFsound P z u huSat
        obtain ⟨hzQ, hvVal⟩ := hGsound Q z v hvSat
        have h1 : (code (first P)).1 = (code (first Q)).1 := hzP.symm.trans hzQ
        have hsub : (code (first Q)).2.1 ⊆ (code (first P)).2.1 := by
          intro j hjQ
          rcases hbr j with ⟨l, hl, hsat⟩ | ⟨l, hl, hsat⟩
          · rw [Finset.mem_singleton.mp hl] at hsat
            simp only [Sum.elim_inr, huVal j, outC, decide_eq_true_eq] at hsat
            exact hsat
          · rw [Finset.mem_singleton.mp hl] at hsat
            simp only [Sum.elim_inr, hvVal j, outE, decide_eq_true_eq] at hsat
            exact absurd hjQ hsat
        have hcardQ : (code (first Q)).2.1.card = bridges / 2 :=
          (Finset.mem_powersetCard.mp (code (first Q)).2.2).2
        have hcardP : (code (first P)).2.1.card = bridges / 2 :=
          (Finset.mem_powersetCard.mp (code (first P)).2.2).2
        have h2val : (code (first Q)).2.1 = (code (first P)).2.1 :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have h2 : (code (first P)).2 = (code (first Q)).2 := Subtype.ext h2val.symm
        have hcode : code (first P) = code (first Q) := Prod.ext h1 h2
        have hfeq : first P = first Q := code.injective hcode
        exact (hequiv P Q).mp hfeq
