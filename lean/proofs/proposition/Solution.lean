import Target
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import Mathlib.Data.Fintype.Sum

open Finset Relation

def stripHoles {n : ℕ} (p : EscapeCell n) : Prop :=
  p.1.val + 1 < n ∧ p.2.val % 3 = 2 ∧ p.2.val + 1 < n

def extraHoles {n : ℕ} (p : EscapeCell n) : Prop :=
  n % 3 = 0 ∧ ((p.1.val = 1 ∧ p.2.val + 1 = n) ∨
    (p.1.val % 3 = 0 ∧ 0 < p.1.val ∧ (p.2.val + 3 = n ∨ p.2.val + 2 = n)))

noncomputable def construction {n : ℕ} : Finset (EscapeCell n) := by
  classical
  exact univ.filter fun p => ¬ stripHoles p ∧ ¬ extraHoles p

theorem mem_construction {n : ℕ} (p : EscapeCell n) :
    p ∈ construction ↔ ¬ stripHoles p ∧ ¬ extraHoles p := by
  classical
  simp [construction]

theorem stripHoles_empty {n : ℕ} {p : EscapeCell n} (hp : stripHoles p) : p ∉ construction :=
  fun h => ((mem_construction p).1 h).1 hp

theorem extraHoles_empty {n : ℕ} {p : EscapeCell n} (hp : extraHoles p) : p ∉ construction :=
  fun h => ((mem_construction p).1 h).2 hp

def stepPath {n : ℕ} (p q : EscapeCell n) : Prop :=
  ReflTransGen (fun x y => escapeAdjacent x y ∧ y ∉ construction) p q

def canEscape {n : ℕ} (p : EscapeCell n) : Prop := ∃ q, escapeEdge q ∧ stepPath p q

theorem escapeBoundary {n : ℕ} {p : EscapeCell n} (hp : escapeEdge p) : canEscape p :=
  ⟨p,hp,ReflTransGen.refl⟩

theorem escapeStep {n : ℕ} {p q : EscapeCell n} (h : escapeAdjacent p q)
    (hq : q ∉ construction) (he : canEscape q) : canEscape p := by
  obtain ⟨w,hw,hr⟩ := he
  exact ⟨w,hw,hr.head ⟨h,hq⟩⟩

theorem stripColumn {n : ℕ} (i : ℕ) (j : Fin n) (hi : i+1<n)
    (hj : j.val % 3=2 ∧ j.val+1<n) : canEscape (⟨i,by omega⟩,j) := by
  induction i with
  | zero => exact escapeBoundary (Or.inl rfl)
  | succ i ih =>
    have hi' : i+1<n := by omega
    let q : EscapeCell n := (⟨i,by omega⟩,j)
    have hq : stripHoles q := ⟨hi',hj⟩
    apply escapeStep (q := q)
    · exact Or.inr ⟨rfl,Or.inr rfl⟩
    · exact stripHoles_empty hq
    · exact ih hi'

theorem extraRow {n : ℕ} (hm : n%3=0) (i : Fin n)
    (hi : i.val%3=0) (hip : 0 < i.val) :
    canEscape (i,⟨n-2,by omega⟩) := by
  have h6 : 6≤n := by have := i.isLt; omega
  let a : EscapeCell n := (i,⟨n-3,by omega⟩)
  let b : EscapeCell n := (i,⟨n-4,by omega⟩)
  have ha : extraHoles a := ⟨hm,Or.inr ⟨hi,hip,Or.inl (by dsimp [a]; omega)⟩⟩
  have hb : stripHoles b := by
    dsimp [b,stripHoles]
    have := i.isLt
    omega
  have hab : escapeAdjacent a b := Or.inl ⟨rfl,Or.inr (by dsimp [a,b]; omega)⟩
  have hmain : escapeAdjacent (i,⟨n-2,by omega⟩) a := Or.inl ⟨rfl,Or.inr (by dsimp [a]; omega)⟩
  apply escapeStep hmain (extraHoles_empty ha)
  apply escapeStep hab (stripHoles_empty hb)
  exact stripColumn i.val b.2 hb.1 hb.2

theorem strip_or_edge_escape {n : ℕ} (p : EscapeCell n) (hp : ¬ escapeEdge p)
    (hj : p.2.val+2 < n ∨ p.2.val%3≠1) : canEscape p := by
  have hi0 : 0 < p.1.val := by by_contra! h; exact hp (Or.inl (by omega))
  have hi : p.1.val+1<n := by have := p.1.isLt; by_contra! h; exact hp (Or.inr (Or.inr (Or.inl (by omega))))
  have hj0 : 0 < p.2.val := by by_contra! h; exact hp (Or.inr (Or.inl (by omega)))
  have hjlast : p.2.val+1<n := by have := p.2.isLt; by_contra! h; exact hp (Or.inr (Or.inr (Or.inr (by omega))))
  by_cases hmod : p.2.val%3=2
  · exact stripColumn p.1.val p.2 hi ⟨hmod,hjlast⟩
  by_cases hz : p.2.val%3=0
  · let q : EscapeCell n := (p.1,⟨p.2.val-1,by have := p.2.isLt; omega⟩)
    have hq : stripHoles q := by dsimp [q,stripHoles]; omega
    exact escapeStep (p := p) (q := q) (Or.inl ⟨rfl,Or.inr (by dsimp [q]; omega)⟩) (stripHoles_empty hq)
      (stripColumn p.1.val q.2 hq.1 hq.2)
  · have h1 : p.2.val%3=1 := by omega
    have hb : p.2.val+2<n := by omega
    let q : EscapeCell n := (p.1,⟨p.2.val+1,by omega⟩)
    have hq : stripHoles q := by dsimp [q,stripHoles]; omega
    exact escapeStep (p := p) (q := q) (Or.inl ⟨rfl,Or.inl rfl⟩) (stripHoles_empty hq)
      (stripColumn p.1.val q.2 hq.1 hq.2)

theorem lower_construction_legal (n : ℕ) : escapeLegal (@construction n) := by
  intro p hp
  by_cases hb : escapeEdge p
  · exact escapeBoundary hb
  have hr0 : 0 < p.1.val := by by_contra! h; exact hb (Or.inl (by omega))
  have hr1 : p.1.val+1<n := by have := p.1.isLt; by_contra! h; exact hb (Or.inr (Or.inr (Or.inl (by omega))))
  have hc1 : p.2.val+1<n := by have := p.2.isLt; by_contra! h; exact hb (Or.inr (Or.inr (Or.inr (by omega))))
  by_cases hgood : p.2.val+2<n ∨ p.2.val%3≠1
  · exact strip_or_edge_escape p hb hgood
  have hc : p.2.val+2=n := by omega
  have hm : n%3=0 := by omega
  by_cases hr : p.1.val=1
  · let q : EscapeCell n := (p.1,⟨p.2.val+1,by omega⟩)
    have hq : extraHoles q := ⟨hm,Or.inl ⟨hr,by dsimp [q]; omega⟩⟩
    exact escapeStep (p := p) (q := q) (Or.inl ⟨rfl,Or.inl rfl⟩)
      (extraHoles_empty hq) (escapeBoundary (Or.inr (Or.inr (Or.inr (by dsimp [q]; omega)))))
  have hrmod : p.1.val%3 ≠ 0 := by
    intro he
    exact ((mem_construction p).1 hp).2 ⟨hm,Or.inr ⟨he,hr0,Or.inr hc⟩⟩
  by_cases h1 : p.1.val%3=1
  · let q : EscapeCell n := (⟨p.1.val-1,by omega⟩,p.2)
    have hq1 : q.1.val%3=0 := by dsimp [q]; omega
    have hq2 : 0 < q.1.val := by dsimp [q]; omega
    have hq : extraHoles q := ⟨hm,Or.inr ⟨hq1,hq2,Or.inr hc⟩⟩
    have hw : canEscape q := by
      have hh := extraRow hm q.1 hq1 hq2
      convert hh using 1
      exact Prod.ext rfl (Fin.ext (by dsimp [q]; omega))
    exact escapeStep (p := p) (q := q) (Or.inr ⟨rfl,Or.inr (by dsimp [q]; omega)⟩)
      (extraHoles_empty hq) hw
  · let q : EscapeCell n := (⟨p.1.val+1,by omega⟩,p.2)
    have hq1 : q.1.val%3=0 := by dsimp [q]; omega
    have hq2 : 0 < q.1.val := by dsimp [q]; omega
    have hq : extraHoles q := ⟨hm,Or.inr ⟨hq1,hq2,Or.inr hc⟩⟩
    have hw : canEscape q := by
      have hh := extraRow hm q.1 hq1 hq2
      convert hh using 1
      exact Prod.ext rfl (Fin.ext (by dsimp [q]; omega))
    exact escapeStep (p := p) (q := q) (Or.inr ⟨rfl,Or.inl rfl⟩)
      (extraHoles_empty hq) hw

open Finset

instance {n : ℕ} : DecidablePred (@stripHoles n) := fun p => by unfold stripHoles; infer_instance
instance {n : ℕ} : DecidablePred (@extraHoles n) := fun p => by unfold extraHoles; infer_instance

theorem strip_bound (n : ℕ) : ({p ∈ (univ : Finset (EscapeCell n)) | stripHoles p}).card ≤
    (n-1) * ((n-1)/3) := by
  classical
  let S := (univ : Finset (EscapeCell n)).filter stripHoles
  let f (p : S) : Fin (n-1) × Fin ((n-1)/3) := by
    have hp := (mem_filter.mp p.property).2
    rcases hp with ⟨hi,hj,hj'⟩
    exact (⟨p.val.1.val,by omega⟩,⟨p.val.2.val/3,by omega⟩)
  have hf : Function.Injective f := by
    intro p q he
    have hi := congrArg (fun x : Fin (n-1) × Fin ((n-1)/3) => x.1.val) he
    have hj := congrArg (fun x : Fin (n-1) × Fin ((n-1)/3) => x.2.val) he
    change p.val.1.val = q.val.1.val at hi
    change p.val.2.val/3 = q.val.2.val/3 at hj
    have hp := (mem_filter.mp p.property).2.2.1
    have hq := (mem_filter.mp q.property).2.2.1
    change p.val.2.val%3 = 2 at hp
    change q.val.2.val%3 = 2 at hq
    exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext (by omega)))
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at h
  simpa [S] using h

theorem extra_bound (n : ℕ) : ({p ∈ (univ : Finset (EscapeCell n)) | extraHoles p}).card ≤
    if n%3=0 then 1 + 2*(n/3-1) else 0 := by
  classical
  split
  · let S := (univ : Finset (EscapeCell n)).filter extraHoles
    let f (p : S) : Unit ⊕ (Fin (n/3-1) × Bool) := by
      have hp := (mem_filter.mp p.property).2
      if h : p.val.1.val=1 ∧ p.val.2.val+1=n then
        exact Sum.inl ()
      else
        obtain ⟨hm,hi,hi',hj⟩ := hp.imp_right (Or.resolve_left · h)
        exact Sum.inr (⟨p.val.1.val/3-1,by have := p.val.1.isLt; omega⟩,
          decide (p.val.2.val+2=n))
    have hf : Function.Injective f := by
      intro p q he
      have hp := (mem_filter.mp p.property).2
      have hq := (mem_filter.mp q.property).2
      unfold f at he
      split at he <;> rename_i hp0 <;> split at he <;> rename_i hq0
      · exact Subtype.ext (Prod.ext (Fin.ext (hp0.1.trans hq0.1.symm)) (Fin.ext (by omega)))
      · cases he
      · cases he
      · have he' := Sum.inr.inj he
        have hi := congrArg (fun x : Fin (n/3-1) × Bool => x.1.val) he'
        have hj := congrArg (fun x : Fin (n/3-1) × Bool => x.2) he'
        obtain ⟨hm,hpi,hpi',hpj⟩ := hp.imp_right (Or.resolve_left · hp0)
        obtain ⟨_,hqi,hqi',hqj⟩ := hq.imp_right (Or.resolve_left · hq0)
        change p.val.1.val/3-1 = q.val.1.val/3-1 at hi
        change decide (p.val.2.val+2=n) = decide (q.val.2.val+2=n) at hj
        have hj' : (p.val.2.val+2=n) ↔ (q.val.2.val+2=n) := by simpa using hj
        refine Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext ?_))
        by_cases h : p.val.2.val+2=n
        · have := hj'.mp h
          omega
        · have h' : q.val.2.val+2≠n := fun hh => h (hj'.mpr hh)
          omega
    have h := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at h
    simpa [S,Nat.mul_comm] using h
  · rename_i h
    have he : ({p ∈ (univ : Finset (EscapeCell n)) | extraHoles p}) = ∅ := by
      ext p
      simp [extraHoles,h]
    simp [he]

theorem construction_holes_bound (n : ℕ) : n^2 ≤ (construction (n := n)).card +
    (n-1)*((n-1)/3) + (if n%3=0 then 1+2*(n/3-1) else 0) := by
  classical
  let S := (univ : Finset (EscapeCell n)).filter stripHoles
  let E := (univ : Finset (EscapeCell n)).filter extraHoles
  have heq : (@construction n) = univ \ (S ∪ E) := by
    ext p
    simp [S,E,mem_construction]
  have hsum := card_sdiff_add_card_eq_card (subset_univ (S ∪ E))
  rw [← heq] at hsum
  have hu := card_union_le S E
  have hs := strip_bound n
  have he := extra_bound n
  change S.card ≤ _ at hs
  change E.card ≤ _ at he
  have hc : (univ : Finset (EscapeCell n)).card = n^2 := by simp [pow_two]
  rw [hc] at hsum
  omega

theorem construction_card_lower (n : ℕ) (hn : 0 < n) :
    (let k := n/3; if n%3=0 then 2*k*(3*k+1) else if n%3=1 then 6*k^2+6*k+1 else (2*k+1)*(3*k+4)) ≤ (construction (n := n)).card := by
  have h := construction_holes_bound n
  let k := n / 3
  have hk : n = 3*k + n%3 := by dsimp [k]; omega
  have hrem : n%3 < 3 := Nat.mod_lt _ (by decide)
  have hn1 : n-1+1 = n := by omega
  by_cases h0 : n%3=0
  · have hkn : 1 ≤ k := by omega
    have h1 : (n-1)/3 = k-1 := by omega
    have h2 : n-1 = 3*k-1 := by omega
    have h3 : k-1+1 = k := by omega
    rw [ite_eq_left h0] at h
    dsimp only
    rw [ite_eq_left h0]
    rw [h1,h2] at h
    have hk' : n = 3*k := by omega
    -- Express subtraction using predecessor k, so all expressions are polynomial.
    let j := k-1
    have hk'' : k=j+1 := by omega
    have hn' : n=3*(j+1) := by omega
    have hsub : 3*k-1 = 3*j+2 := by omega
    change n^2 ≤ (construction (n := n)).card + (3*k-1)*(k-1) + (1+2*(k-1)) at h
    have hnorm : (3*(j+1))^2 ≤ (construction (n := n)).card + (3*j+2)*j + (1+2*j) := by
      calc
        (3*(j+1))^2 = n^2 := by rw [← hn']
        _ ≤ (construction (n := n)).card + (3*k-1)*(k-1) + (1+2*(k-1)) := h
        _ = _ := by rw [hsub]
    change 2*k*(3*k+1) ≤ (construction (n := n)).card
    rw [hk'']
    have heq : 2*(j+1)*(3*(j+1)+1) + (3*j+2)*j + (1+2*j) = (3*(j+1))^2 := by ring
    rw [← heq] at hnorm
    omega
  · have h1 : 0<n%3 := by omega
    have hdiv : (n-1)/3=k := by omega
    rw [ite_eq_right h0, add_zero] at h
    dsimp only
    rw [ite_eq_right h0]
    rw [hdiv] at h
    by_cases h1' : n%3=1
    · have hn' : n=3*k+1 := by omega
      have hsub : n-1=3*k := by omega
      have hnorm : (3*k+1)^2 ≤ (construction (n := n)).card + 3*k*k := by
        calc
          (3*k+1)^2 = n^2 := by rw [← hn']
          _ ≤ (construction (n := n)).card + (n-1)*k := h
          _ = _ := by rw [hsub]
      rw [ite_eq_left h1']
      change 6*k^2+6*k+1 ≤ (construction (n := n)).card
      have heq : (6*k^2+6*k+1) + 3*k*k = (3*k+1)^2 := by ring
      rw [← heq] at hnorm
      omega
    · have hn' : n=3*k+2 := by omega
      have hsub : n-1=3*k+1 := by omega
      have hnorm : (3*k+2)^2 ≤ (construction (n := n)).card + (3*k+1)*k := by
        calc
          (3*k+2)^2 = n^2 := by rw [← hn']
          _ ≤ (construction (n := n)).card + (n-1)*k := h
          _ = _ := by rw [hsub]
      rw [ite_eq_right h1']
      change (2*k+1)*(3*k+4) ≤ (construction (n := n)).card
      have heq : (2*k+1)*(3*k+4) + (3*k+1)*k = (3*k+2)^2 := by ring
      rw [← heq] at hnorm
      omega

open Finset

theorem escape_maximum_exists (n : ℕ) : ∃ m, escapeMaximum n m := by
  classical
  let S : Finset (Finset (EscapeCell n)) := univ.filter escapeLegal
  obtain ⟨s,hs,hmax⟩ := exists_max_image S Finset.card ⟨∅,by simp [S,escapeLegal]⟩
  exact ⟨s.card,⟨s,(mem_filter.mp hs).2,rfl⟩,fun t ht => hmax t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨m,hm⟩ := escape_maximum_exists n
  refine ⟨m,hm,?_⟩
  exact (construction_card_lower n hn).trans (hm.2 _ (lower_construction_legal n))
