;; Copyright (C) 2022-2026 David S. Hardin
;;
;; License: (An MIT/X11-style license)
;;
;;   Permission is hereby granted, free of charge, to any person obtaining a
;;   copy of this software and associated documentation files (the "Software"),
;;   to deal in the Software without restriction, including without limitation
;;   the rights to use, copy, modify, merge, publish, distribute, sublicense,
;;   and/or sell copies of the Software, and to permit persons to whom the
;;   Software is furnished to do so, subject to the following conditions:
;;
;;   The above copyright notice and this permission notice shall be included in
;;   all copies or substantial portions of the Software.
;;
;;   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
;;   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
;;   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
;;   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
;;   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
;;   FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
;;   DEALINGS IN THE SOFTWARE.

(in-package "RTL")

(include-book "aset-thms")


(SET-IGNORE-OK T)

;; Unfortunately, conflicts exist between arithmetic-5 and RTL that can 
;; severely slow down some proofs.  Much of this can be avoided by
;; disabling the following lemmas:

(in-theory
 #!acl2(disable |(mod (+ x y) z) where (<= 0 z)| |(mod (+ x (- (mod a b))) y)|
                |(mod (mod x y) z)| |(mod (+ x (mod a b)) y)| mod-cancel-*-const
                cancel-mod-+ reduce-additive-constant-< ash-to-floor |(floor x 2)|
                |(equal x (if a b c))| |(equal (if a b c) x)| |(logior 1 x)|
                mod-theorem-one-b |(mod (- x) y)| simplify-products-gather-exponents-<
                <<-trichotomy <<-asymmetric <<-transitive))

(in-theory (enable aset_init-loop-0 aset_init-loop-1 aset_init aset_len-loop-0
                   aset_len aset_len_free-loop-0 aset_len_free aset_element_count-loop-0 aset_element_count
                   aset_find_val_from-loop-0 aset_find_val_from aset_element_index aset_is_element))

 
(defthmd aset_find_val_from-loop-0-opener--thm
  (implies
   (and (integerp countdown)
        (< 0 countdown)
        (= (+ (ARR_SZ) 3) retval)
        (< 0 idx)
        (< idx (ARR_SZ))
        (not (= (ag idx (ag 'anext aset)) (ag 'used_lst aset)))
        (not (= (si (ag (ag idx (ag 'anext aset)) (ag 'avals aset)) 64) (si val 64))))
   (= (aset_find_val_from-loop-0 countdown val aset idx retval)
      (aset_find_val_from-loop-0 (1- countdown) val aset (bits (ag idx (ag 'anext aset)) 63 0) retval))))


(defthm aset_find_val_from-loop-0-mv-nth-1-integerp--thm
  (implies
   (and (integerp idx)
        (integerp retval))
   (integerp (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval)))))

(defthm aset_find_val_from-loop-0-mv-nth-1-acl2-numberp--thm
  (implies (acl2-numberp retval)
           (acl2-numberp (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval)))))


(defthm aset_find_val_from-loop-0-mv-nth-1-gt-0--thm
  (implies (< 0 retval)
           (> (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval)) 0)))

(defthm aset_find_val_from-loop-0-mv-nth-1-le-retval--thm
  (<= (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval)) retval))


(defthm aset_find_val_from-loop-0-mv-nth-1-ne-ARR_SZ--thm
  (implies
   (and (not (= idx retval))
        (< (ARR_SZ) retval))
   (not (= (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval)) (ARR_SZ)))))

(defthm aset_find_val_from-loop-0-mv-nth-1-ne-ARR_SZ-plus-1--thm
  (implies
   (and (not (= idx retval))
        (< (+ (ARR_SZ) 1) retval))
   (not (= (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval)) (+ (ARR_SZ) 1)))))


(defthm aset_find_val_from-loop-0-retval-lt-ARR_SZ-plus-3-mv-nth-1-lt-ARR_SZ-plus-3--thm
  (implies (< retval (+ (ARR_SZ) 3))
           (< (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval)) (+ (ARR_SZ) 3))))


(defthm aset_find_val_from-loop-0-car-integerp--thm
  (implies (integerp idx)
           (integerp (car (aset_find_val_from-loop-0 countdown val aset idx retval)))))


(defthm aset_find_val_from-integerp--thm
  (implies (integerp previ)
           (integerp (aset_find_val_from previ val aset))))


(defthm aset_find_val_from-gt-0--thm
  (implies (asetp aset)
           (> (aset_find_val_from previ val aset) 0)))


(defthm aset_find_val_from-le-ARR_SZ-plus-3--thm
  (implies (asetp aset)
           (<= (aset_find_val_from previ val aset) (+ (ARR_SZ) 3))))


(DEFTHM ASET_FIND_VAL_FROM-NE-ARR_SZ--THM
  (IMPLIES
   (AND (ASETP ASET)
	(<= PREVI (ARR_SZ)))
   (NOT (= (ASET_FIND_VAL_FROM PREVI VAL ASET) (ARR_SZ))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  :S :TOP
  (:PROVE :HINTS
   (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-NE-ARR_SZ--THM
                             (COUNTDOWN (ARR_SZ))
                             (IDX PREVI)
                             (RETVAL (+ (ARR_SZ) 3))))))))


(defthmd aset_find_val_from-loop-0-mv-nth-1-lt-ARR_SZ-plus-3-countdown-plus-1--thm
  (implies
   (and (integerp countdown)
        (< (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval)) (+ (ARR_SZ) 3)))
   (= (aset_find_val_from-loop-0 countdown val aset idx retval)
      (aset_find_val_from-loop-0 (1+ countdown) val aset idx retval))))


;; Subgoal 2

(defthmd aset_find_val_from-loop-0-used_head-eq-used_lst-car-aux-1a--thm
  (implies
   (equal (ag (used_head aset)
              (ag 'anext aset))
          (used_head aset))
   (equal
    (car (aset_find_val_from-loop-0 countdown val aset (used_head aset) retval))
    (used_head aset))))


(DEFTHM ASET_FIND_VAL_FROM-USED_LST-EQ-ARR_SZ--THM
  (IMPLIES (= (AG 'USED_LST ASET) (ARR_SZ))
           (> (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ)))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 2)
  (:REWRITE ASET_FIND_VAL_FROM)
  (:SUCCEED :S)
  (:= (+ (ARR_SZ) 3))
  :TOP :BASH))

(defthm aset_find_val_from-used_head-eq-used_lst-eq-ARR_SZ--thm
  (implies
   (and (asetp aset)
        (= (used_head aset) (ARR_SZ)))
   (> (aset_find_val_from (ag 'used_lst aset) val aset) (ARR_SZ)))
  :hints (("Goal" :in-theory (e/d (used_head) ()))))


(defthm aset_find_val_from-loop-0-mv-nth-1-lt-ARR_SZ-means-car-lt-ARR_SZ--thm
  (implies
   (and  (< (+ (ARR_SZ) 1) retval)
        (not (= idx retval))
        (< (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
           (ARR_SZ)))
   (< (car (aset_find_val_from-loop-0 countdown val aset idx retval)) (ARR_SZ))))


(defthmd aset_find_val_from-loop-0-car-lt-ARR_SZ--thm
  (implies
   (and (asetp aset)
        (< idx (ARR_SZ)))
   (< (car (aset_find_val_from-loop-0 countdown val aset idx retval)) (ARR_SZ))))


(defthmd aset_find_val_from-loop-0-mv-nth-1-lt-ARR_SZ-means-car-gt-0--thm
  (implies
   (and  (< (+ (ARR_SZ) 1) retval)
        (not (= idx retval))
        (< (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval)) (ARR_SZ)))
   (< 0 (car (aset_find_val_from-loop-0 countdown val aset idx retval)))))


(defthm aset_find_val_from-loop-0-mv-nth-1-lt-ARR_SZ-mv-nth-1-eq-car--thm
  (implies
   (and (< (+ (ARR_SZ) 1) retval)
        (not (= idx retval))
        (< (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
           (ARR_SZ)))
   (= (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
      (car (aset_find_val_from-loop-0 countdown val aset idx retval)))))


(defthmd aset_find_val_from-loop-0-countdown-eq-1-post-match-loop-mv-nth-1-eq-arr_sz-plus-2--thm
  (implies
   (and (< 0 idx)
        (< idx (ARR_SZ))
        (not (= (used_head aset) (ag 'used_lst aset)))
        (= (si (ag (ag idx (ag 'anext aset)) (ag 'avals aset)) 64)
           (si val 64))
        (= (ag (ag idx (ag 'anext aset)) (ag 'anext aset))
           (ag idx (ag 'anext aset))))
   (= (mv-nth 1 (aset_find_val_from-loop-0 1 val aset idx (+ (ARR_SZ) 3)))
      (+ (ARR_SZ) 2))))


(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-COUNTDOWN-EQ-1-NO-MATCH-MV-NTH-1-NE-ARR_SZ-PLUS-2--THM
  (IMPLIES
   (NOT (= (SI (AG (AG IDX (AG 'ANEXT ASET)) (AG 'AVALS ASET)) 64)
           (SI VAL 64)))
   (NOT (= (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3)))
           (+ (ARR_SZ) 2))))
  :INSTRUCTIONS
  (:PROMOTE
   (:DIVE 1 1 2)
   (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
   :S :S
   (:CASESPLIT (EQUAL (AG IDX (AG 'ANEXT ASET)) (AG 'USED_LST ASET)))
   :S :UP :S (:= (+ (ARR_SZ) 3))
   :TOP :BASH
   :S :UP :S (:= (+ (ARR_SZ) 3))
   :TOP :BASH))


(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-POST-MATCH-MV-NTH-1-LT-ARR_SZ-NO-LOOP--THM
  (IMPLIES
   (AND (INTEGERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (NOT (EQUAL (USED_HEAD ASET)
                    (AG 'USED_LST ASET)))
        (EQUAL (SI (AG (AG IDX (AG 'ANEXT ASET))
                       (AG 'AVALS ASET))
                   64)
               (SI VAL 64))
        (< (MV-NTH 1
                   (ASET_FIND_VAL_FROM-LOOP-0 (ARR_SZ) VAL ASET IDX (+ (ARR_SZ) 3)))
           (ARR_SZ)))
   (NOT (EQUAL (AG (AG IDX (AG 'ANEXT ASET))
                   (AG 'ANEXT ASET))
               (AG IDX (AG 'ANEXT ASET)))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 6)
  (:DIVE 1 1 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :UP :S (:= (+ (ARR_SZ) 2))
  :TOP :BASH))


(DEFTHMD ASET_FIND_VAL_FROM-POST-MATCH-LT-ARR_SZ-NO-LOOP--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP IDX)
	(< 0 IDX)
	(< IDX (ARR_SZ))
	(NOT (= (USED_HEAD ASET) (AG 'USED_LST ASET)))
	(= (SI (AG (AG IDX (AG 'ANEXT ASET)) (AG 'AVALS ASET)) 64)
           (SI VAL 64))
	(< (ASET_FIND_VAL_FROM IDX VAL ASET) (ARR_SZ)))
   (NOT (= (AG (AG IDX (AG 'ANEXT ASET)) (AG 'ANEXT ASET))
           (AG IDX (AG 'ANEXT ASET)))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CASESPLIT (<= (ARR_SZ) (AG 'USED_LST ASET)))
  :BASH
  (:CLAIM (NOT (= (USED_HEAD ASET) (AG 'USED_LST ASET))))
  (:CONTRAPOSE 9)
  (:DIVE 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 9)
  (:CONTRAPOSE 7)
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  (:S :HANDS-OFF (ARR_SZ))
  :TOP
  (:CONTRAPOSE 7)
  (:PROVE :HINTS
   (("Goal" :USE
     (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-POST-MATCH-MV-NTH-1-LT-ARR_SZ-NO-LOOP--THM)))))) 


(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-POST-MATCH-NO-LOOP-MV-NTH-1-EQ-IDX--THM
  (IMPLIES
   (AND (INTEGERP COUNTDOWN)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (< 0 COUNTDOWN)
        (= (SI (AG (AG IDX (AG 'ANEXT ASET)) (AG 'AVALS ASET)) 64)
           (SI VAL 64))
        (NOT (= (AG (AG IDX (AG 'ANEXT ASET)) (AG 'ANEXT ASET))
                (AG IDX (AG 'ANEXT ASET)))))
   (= (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX (+ (ARR_SZ) 3)))
      IDX))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S
  (:CASESPLIT (NOT (< 0 (+ -1 COUNTDOWN))))
  :S :UP :S :TOP :BASH :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :TOP (:DIVE 1 2 1)
  (:= NIL)
  :TOP :BASH))


(defthm aset_find_val_from-loop-0-mv-nth-1-lt-ARR_SZ-ag-car-aepfl0-avals-ne-val--thm
  (implies
   (and (asetp aset)
        (not (= (si (ag idx (ag 'avals aset)) 64)
                (si val 64))))
   (not (= (si (ag (car (aset_find_val_from-loop-0 countdown val aset idx retval))
                   (ag 'avals aset))
               64)
           (si val 64)))))


(DEFTHM ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-LT-ARR_SZ-AG-MV-NTH-1-AEPFL0-AVALS-NE-VAL--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (+ (ARR_SZ) 1) RETVAL)
        (NOT (= IDX RETVAL))
        (NOT (= (SI (AG IDX (AG 'AVALS ASET)) 64)
                (SI VAL 64)))
        (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX RETVAL))
           (ARR_SZ)))
   (NOT (= (SI (AG (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX RETVAL))
                   (AG 'AVALS ASET))
               64)
           (SI VAL 64))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM
   (= (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX RETVAL))
      (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX RETVAL)))
   :HINTS (("Goal" :USE
            (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-LT-ARR_SZ-MV-NTH-1-EQ-CAR--THM))))
  (:DIVE 1 1 1 1)
  (:= (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX RETVAL)))
  :TOP
  (:PROVE
   :HINTS (("Goal" :USE
           (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-LT-ARR_SZ-AG-CAR-AEPFL0-AVALS-NE-VAL--THM))))))


(defthmd aset_find_val_from-lt-arr_sz-aset_find_val_from-loop-0-mv-nth-1-lt-arr_sz--thm
  (implies (< (aset_find_val_from idx val aset) (ARR_SZ))
           (< (aset_find_val_from-loop-0 (arr_sz) val aset idx (+ (ARR_SZ) 3)) (ARR_SZ))))


(DEFTHM ASET_FIND_VAL_FROM-LT-ARR_SZ-AG-AVALS-NE-VAL--THM
  (IMPLIES
   (AND (ASETP ASET)
        (NOT (= (SI (AG (AG 'USED_LST ASET) (AG 'AVALS ASET)) 64)
                (SI VAL 64)))
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ)))
   (NOT (= (SI (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                   (AG 'AVALS ASET))
               64)
           (SI VAL 64))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (< (AG 'USED_LST ASET) (ARR_SZ)))
  (:CLAIM (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ)))
  (:CONTRAPOSE 5)
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  :S :TOP (:CONTRAPOSE 5)
  (:CLAIM
   (= (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (ARR_SZ) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
      (CAR (ASET_FIND_VAL_FROM-LOOP-0 (ARR_SZ) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
   :HINTS
   (("Goal" :USE
     (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-LT-ARR_SZ-MV-NTH-1-EQ-CAR--THM
                 (COUNTDOWN (ARR_SZ))
                 (IDX (AG 'USED_LST ASET))
                 (RETVAL (+ (ARR_SZ) 3))))))
  (:DIVE 1 1 1 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  :S :TOP
  (:PROVE :HINTS
   (("Goal" :USE
     (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-LT-ARR_SZ-AG-MV-NTH-1-AEPFL0-AVALS-NE-VAL--THM
                 (COUNTDOWN (ARR_SZ))
                 (IDX (AG 'USED_LST ASET))
                 (RETVAL (+ (ARR_SZ) 3))))))))


(defthm aset_find_val_from-loop-0-mv-nth-1-lt-ARR_SZ-means-ag-anext-eq-val--thm
  (implies
   (and (< (+ (ARR_SZ) 1) retval)
        (not (= idx retval))
        (< (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
           (ARR_SZ)))
   (= (si (ag (ag (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
                  (ag 'anext aset))
              (ag 'avals aset))
          64)
      (si val 64))))


(DEFTHM ASET_FIND_VAL_FROM-AG-ANEXT-OF-AG-AVALS--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ)))
   (= (SI (AG (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                  (AG 'ANEXT ASET))
              (AG 'AVALS ASET))
          64)
      (SI VAL 64)))
  :INSTRUCTIONS
  (:PROMOTE
   (:CASESPLIT (<= (ARR_SZ) (AG 'USED_LST ASET)))
   :BASH (:CONTRAPOSE 2)
   (:DIVE 1 1)
   (:REWRITE ASET_FIND_VAL_FROM)
   :S :S
   (:CASESPLIT (EQUAL (AG 'USED_LST ASET)
                      (AG (AG 'USED_LST ASET)
                          (AG 'ANEXT ASET))))
   :S
   (:CASESPLIT (EQUAL (SI (AG (AG 'USED_LST ASET)
                              (AG 'AVALS ASET))
                          64)
                      (SI VAL 64)))
   :S (:CLAIM (INTEGERP (AG 'USED_LST ASET)))
   (:CLAIM (<= 0 (AG 'USED_LST ASET)))
   (:CLAIM (< (AG 'USED_LST ASET) (EXPT 2 64)))
   :S :TOP :BASH
   (:S :HANDS-OFF (ARR_SZ))
   :TOP :BASH
   (:S :HANDS-OFF (ARR_SZ))
   :TOP (:CONTRAPOSE 2)
   (:DIVE 1 1 1 1)
   (:REWRITE ASET_FIND_VAL_FROM)
   (:S :HANDS-OFF (ARR_SZ))
   :TOP
   (:CLAIM (< (+ (ARR_SZ) 1) (+ (ARR_SZ) 3)))
   (:CLAIM (NOT (= (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
   (:PROVE :HINTS
    (("Goal" :USE
     (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-LT-ARR_SZ-MEANS-AG-ANEXT-EQ-VAL--THM
                 (COUNTDOWN (ARR_SZ))
                 (IDX (AG 'USED_LST ASET))
                 (RETVAL (+ (ARR_SZ) 3))))))))


;; Subgoal *1/2

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-LT-ARR_SZ-CAR-EQ-MV-NTH-1-AUX-1--THM
  (IMPLIES
   (AND (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (ACL2-NUMBERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (EQUAL (SI (AG (AG IDX (AG 'ANEXT ASET))
                       (AG 'AVALS ASET))
                   64)
               (SI VAL 64))
        (NOT (EQUAL (AG (AG IDX (AG 'ANEXT ASET))
                        (AG 'ANEXT ASET))
                    (AG IDX (AG 'ANEXT ASET))))
        (< (MV-NTH 1
                   (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))
           (ARR_SZ)))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))
          (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S
  (:CASESPLIT (NOT (< 0 (+ -1 COUNTDOWN))))
  :S :UP :S :TOP (:DIVE 2 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :UP :S :TOP :BASH
  :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :UP :UP
  (:CLAIM (NOT (EQUAL IDX (+ (ARR_SZ) 3))))
  :S :UP :S :TOP (:DIVE 2 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :UP :S :TOP :BASH))


(defthmd aset_find_val_from-loop-0-mv-nth-1-lt-ARR_SZ-car-eq-mv-nth-1--thm
  (implies
   (and (< (+ (ARR_SZ) 1) retval)
        (< (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
           (ARR_SZ)))
   (= (car (aset_find_val_from-loop-0 countdown val aset idx retval))
      (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))))
  :hints (("Subgoal *1/2"
           :use (:instance aset_find_val_from-loop-0-mv-nth-1-lt-arr_sz-car-eq-mv-nth-1-aux-1--thm))))
 

(DEFTHM ASET_FIND_VAL_FROM-LT-ARR_SZ-USED_HEAD-EQ-USED_LST--THM
  (IMPLIES
   (AND (ASETP ASET)
        (= (USED_HEAD ASET) (AG 'USED_LST ASET))
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ)))
   (= (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
      (AG 'USED_LST ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CASESPLIT (<= (ARR_SZ) (AG 'USED_LST ASET)))
  :BASH (:CONTRAPOSE 2)
  (:DIVE 1 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 2)
  (:DIVE 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  :S :S
  (:CASESPLIT (NOT (EQUAL (SI (AG (AG 'USED_LST ASET)
                                  (AG 'AVALS ASET))
                              64)
                          (SI VAL 64))))
  :TOP :BASH :S
  (:CLAIM (INTEGERP (AG 'USED_LST ASET)))
  (:CLAIM (<= 0 (AG 'USED_LST ASET)))
  (:CLAIM (< (AG 'USED_LST ASET) (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :TOP :BASH))


(defthm aset_find_val_from-loop-0-mv-nth-1-lt-ARR_SZ-no-cycle--thm
  (implies
   (and (< (+ (ARR_SZ) 1) retval)
        (not (= idx retval))
        (< (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval)) (ARR_SZ)))
   (not (= (ag (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
               (ag 'anext aset))
           (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))))))


(DEFTHM ASET_FIND_VAL_FROM-AG-VALS-NO-CYCLE--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ))
        (NOT (= (AG 'USED_LST ASET) (USED_HEAD ASET))))
   (NOT (= (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
               (AG 'ANEXT ASET))
           (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CASESPLIT (<= (ARR_SZ) (AG 'USED_LST ASET)))
  :BASH (:CONTRAPOSE 3)
  (:DIVE 2)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 3)
  (:DIVE 1 1 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  (:S :HANDS-OFF (ARR_SZ))
  :UP :UP (:DIVE 2)
  (:REWRITE ASET_FIND_VAL_FROM)
  (:S :HANDS-OFF (ARR_SZ))
  :TOP
  (:CLAIM (< (+ (ARR_SZ) 1) (+ (ARR_SZ) 3)))
  (:CLAIM (NOT (= (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
  (:CONTRAPOSE 2)
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  (:S :HANDS-OFF (ARR_SZ))
  :TOP (:CONTRAPOSE 2)
  (:PROVE :HINTS
   (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-LT-ARR_SZ-NO-CYCLE--THM
			     (COUNTDOWN (ARR_SZ))
			     (IDX (AG 'USED_LST ASET))
			     (RETVAL (+ (ARR_SZ) 3))))))))


(defthm aset_find_val_from-loop-0-mv-nth-1-lt-ARR_SZ-ag-anext-no-cycle--thm
  (implies
   (and (< (+ (ARR_SZ) 1) retval)
        (not (= idx retval))
        (< (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
           (ARR_SZ)))
   (not (= (ag (ag (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
                   (ag 'anext aset))
               (ag 'anext aset))
           (ag (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
               (ag 'anext aset))))))


(DEFTHM ASET_FIND_VAL_FROM-LT-ARR_SZ-AG-ANEXT-NO-CYCLE--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
           (ARR_SZ))
        (NOT (= (AG 'USED_LST ASET) (USED_HEAD ASET))))
   (NOT (= (AG (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                   (AG 'ANEXT ASET))
               (AG 'ANEXT ASET))
           (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
               (AG 'ANEXT ASET)))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CASESPLIT (<= (ARR_SZ) (AG 'USED_LST ASET)))
  :BASH (:CONTRAPOSE 3)
  (:DIVE 2)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 3)
  (:DIVE 1 1 1 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  (:S :HANDS-OFF (ARR_SZ))
  :UP :UP :UP (:DIVE 2 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  (:S :HANDS-OFF (ARR_SZ))
  :TOP
  (:CLAIM (< (+ (ARR_SZ) 1) (+ (ARR_SZ) 3)))
  (:CLAIM (NOT (= (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
  (:CONTRAPOSE 2)
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  (:S :HANDS-OFF (ARR_SZ))
  :TOP (:CONTRAPOSE 2)
  (:PROVE :HINTS
   (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-LT-ARR_SZ-AG-ANEXT-NO-CYCLE--THM
			     (COUNTDOWN (ARR_SZ))
			     (IDX (AG 'USED_LST ASET))
			     (RETVAL (+ (ARR_SZ) 3))))))))


(defthm aset_find_val_from-loop-0-idx-ne-used_lst-mv-nth-1-ne-used_lst--thm
  (implies
   (and (asetp aset)
        (< (+ (ARR_SZ) 1) retval)
        (not (= idx retval))
        (not (= idx (ag 'used_lst aset))))
   (not (= (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
           (ag 'used_lst aset)))))

(defthm aset_find_val_from-loop-0-idx-ne-used_lst-car-ne-used_lst--thm
  (implies
   (and (asetp aset)
        (not (= idx (ag 'used_lst aset))))
   (not (= (car (aset_find_val_from-loop-0 countdown val aset idx retval))
           (ag 'used_lst aset)))))


(defthm aset_find_val_from-loop-0-val-not-at-used_head-mv-nth-1-ne-used_lst--thm
  (implies
   (and (asetp aset)
        (= (+ (ARR_SZ) 3) retval)
        (not (= (si (ag (used_head aset) (ag 'avals aset)) 64)
                (si val 64))))
   (not (= (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx retval))
           (ag 'used_lst aset))))
  :hints (("Goal" :in-theory (e/d (used_head) ()))))

;; Doesn't work for ARR_SZ == 2
;; unneeded???
(defthmd aset_find_val_from-loop-0-val-not-at-used_head-car-ne-used_lst--thm
  (implies
   (and (asetp aset)
        (integerp countdown)
        (< 0 countdown)
        (= (+ (ARR_SZ) 3) retval)
        (not (= (used_head aset)
		(ag 'used_lst aset)))
        (not (= (si (ag (used_head aset)
		        (ag 'avals aset)) 64)
                (si val 64))))
   (not (= (car (aset_find_val_from-loop-0 countdown val aset idx retval))
           (ag 'used_lst aset))))
  :hints (("Goal" :in-theory (e/d (used_head) ()))))


(DEFTHM ASET_FIND_VAL_FROM-VAL-NOT-AT-USED_HEAD-NE-USED_LST--THM
  (IMPLIES
   (AND (ASETP ASET)
        (NOT (= (SI (AG (USED_HEAD ASET) (AG 'AVALS ASET)) 64)
                (SI VAL 64))))
   (NOT (= (ASET_FIND_VAL_FROM (USED_HEAD ASET) VAL ASET)
           (AG 'USED_LST ASET))))
 :INSTRUCTIONS
 (:PROMOTE (:CASESPLIT (<= (ARR_SZ) (AG 'USED_LST ASET)))
  :BASH
  (:CLAIM (NOT (= (SI (AG (USED_HEAD ASET) (AG 'AVALS ASET))
                      64)
                  (SI VAL 64))))
  (:CONTRAPOSE 4)
  (:DIVE 1 1 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 4)
  (:CASESPLIT (= (USED_HEAD ASET)
                 (AG 'USED_LST ASET)))
  (:CLAIM (= (USED_HEAD ASET)
             (AG 'USED_LST ASET)))
  (:CONTRAPOSE 6)
  (:DIVE 1 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 6)
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  :S :S
  (:DIVE 1 1 2)
  (:= (ARR_SZ))
  :TOP
  (:CLAIM (< (USED_HEAD ASET) (ARR_SZ)))
  :S
  (:CLAIM (EQUAL (USED_HEAD ASET)
                 (AG (USED_HEAD ASET) (AG 'ANEXT ASET))))
  :S
  (:DIVE 1 1)
  (:= (+ (ARR_SZ) 3))
  :TOP :BASH (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  :S :S :TOP
  (:CLAIM (NOT (= (USED_HEAD ASET)
                  (AG 'USED_LST ASET))))
  (:CONTRAPOSE 6)
  (:DIVE 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 6)
  :S
  (:DIVE 1 1 2 1)
  (:= (ARR_SZ))
  :UP (:DIVE 5)
  (:= (+ (ARR_SZ) 3))
  :TOP
  (:PROVE :HINTS
   (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-VAL-NOT-AT-USED_HEAD-MV-NTH-1-NE-USED_LST--THM
                             (COUNTDOWN (ARR_SZ))
                             (IDX (USED_HEAD ASET))
                             (RETVAL (+ (ARR_SZ) 3))))))))	      


(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-AUX-1--THM
  (IMPLIES
   (AND (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX)))
        (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX)) (ARR_SZ)))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
          (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 2 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  (:CLAIM (INTEGERP (+ -1 COUNTDOWN)))
  :S (:CLAIM (< 0 (+ -1 COUNTDOWN)))
  (:CLAIM (NOT (EQUAL IDX (+ (ARR_SZ) 3))))
  :TOP (:CONTRAPOSE 5)
  :S (:CONTRAPOSE 5)
  (:DIVE 2 1)
  :S :UP :S :TOP (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  (:CLAIM (INTEGERP COUNTDOWN))
  :S :UP
  :S :TOP :BASH))


(defthm aset_find_val_from-loop-0-boundary--thm
  (implies
   (and (integerp countdown)
        (<= (+ (ARR_SZ) 3) (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx (+ (ARR_SZ) 3))))
        (< (mv-nth 1 (aset_find_val_from-loop-0 (1+ countdown) val aset idx (+ (ARR_SZ) 3))) (ARR_SZ)))
   (= (car (aset_find_val_from-loop-0 (1+ countdown) val aset idx (+ (ARR_SZ) 3)))
      (car (aset_find_val_from-loop-0 countdown val aset idx (+ (ARR_SZ) 3)))))
   :hints (("Subgoal *1/1.12" :use (:instance aset_find_val_from-loop-0-boundary-aux-1--thm))
           ("Subgoal *1/1.11" :use (:instance aset_find_val_from-loop-0-boundary-aux-1--thm))
           ("Subgoal *1/1.10" :use (:instance aset_find_val_from-loop-0-boundary-aux-1--thm))))


;; Subgoal *1/6.1

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-GE-ARR_SZ-PLUS-3-NE-VAL-AUX-1--THM
  (IMPLIES
   (AND (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))
           (+ (ARR_SZ) 3))
        (INTEGERP IDX)
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))))
   (NOT (EQUAL (SI (AG (AG IDX (AG 'ANEXT ASET))
                           (AG 'AVALS ASET))
                       64)
               (SI VAL 64))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 7)
  (:DIVE 1 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S (:CLAIM (< 0 (+ -1 COUNTDOWN)))
  :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :UP :UP
  (:CLAIM (NOT (EQUAL IDX (+ (ARR_SZ) 3))))
  :S :UP :S :TOP
  (:CONTRAPOSE 7)
  :BASH))


;; Subgoal *1/2''

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-GE-ARR_SZ-PLUS-3-NE-VAL-AUX-2--THM
  (IMPLIES
   (AND (< 0 IDX)
        (< IDX (ARR_SZ))
        (INTEGERP IDX)
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3)))))
   (NOT (EQUAL (SI (AG (AG IDX (AG 'ANEXT ASET))
                       (AG 'AVALS ASET))
                64)
               (SI VAL 64))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 4)
  (:DIVE 1 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S
  (:CASESPLIT (EQUAL (AG (AG IDX (AG 'ANEXT ASET))
                         (AG 'ANEXT ASET))
                     (AG IDX (AG 'ANEXT ASET))))
  :S :UP :S :TOP :BASH
  :S :UP :S :TOP :BASH))


(defthm aset_find_val_from-loop-0-ge-ARR_SZ-plus-3-ne-val--thm
  (implies
   (and (integerp countdown) (< 0 countdown) (integerp idx) (< 0 idx) (< idx (ARR_SZ))
        (>= (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx (+ (ARR_SZ) 3))) (+ (ARR_SZ) 3)))
   (not (= (si (ag (ag idx (ag 'anext aset)) (ag 'avals aset)) 64) (si val 64))))
 :hints (("Subgoal *1/6.1" :use (:instance aset_find_val_from-loop-0-ge-ARR_SZ-plus-3-ne-val-aux-1--thm))
         ("Subgoal *1/2" :use (:instance aset_find_val_from-loop-0-ge-ARR_SZ-plus-3-ne-val-aux-2--thm))))


;; Subgoal *1/1.14

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-0-AUX-1--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (EQUAL (SI (AG (AG IDX (AG 'ANEXT ASET))
                       (AG 'AVALS ASET))
                   64)
               (SI VAL 64))
        (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))
           (+ (ARR_SZ) 3))
        (INTEGERP IDX)
        (<= 0 COUNTDOWN)
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX)))
        (<= (ARR_SZ)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
          (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 11)
  (:DIVE 1 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :UP
  :UP (:CLAIM (NOT (EQUAL IDX (+ (ARR_SZ) 3))))
  :S :UP :S :TOP :BASH)) 

;; Subgoal *1/1.13

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-0-AUX-2--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (EQUAL (SI (AG (AG IDX (AG 'ANEXT ASET))
                       (AG 'AVALS ASET))
                   64)
               (SI VAL 64))
        (NOT (EQUAL (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))
                        (AG 'ANEXT ASET))
                    (AG 'USED_LST ASET)))
        (INTEGERP IDX)
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX)))
        (EQUAL (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))
                   (AG 'ANEXT ASET))
               (AG 'USED_LST ASET))
        (<= (ARR_SZ)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
          (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 11)
  (:DIVE 1 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :UP
  :UP (:CLAIM (NOT (EQUAL IDX (+ (ARR_SZ) 3))))
  :S :UP :S :TOP :BASH))

;; Subgoal *1/1.11

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-0-AUX-3--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (EQUAL (SI (AG (AG IDX (AG 'ANEXT ASET))
                       (AG 'AVALS ASET))
                   64)
               (SI VAL 64))
        (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))
               (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3))))
        (INTEGERP IDX)
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX)))
        (EQUAL (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))
                   (AG 'ANEXT ASET))
               (AG 'USED_LST ASET))
        (<= (ARR_SZ)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
          (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 11)
  (:DIVE 1 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :UP
  :UP (:CLAIM (NOT (EQUAL IDX (+ (ARR_SZ) 3))))
  :S :UP :S :TOP :BASH))

(defthmd aset_find_val_from-loop-0-boundary-0--thm
  (implies
   (and (asetp aset)
        (integerp idx)
        (integerp countdown)
        (<= (+ (ARR_SZ) 3) (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx (+ (ARR_SZ) 3))))
        (= (ag (car (aset_find_val_from-loop-0 countdown val aset idx (+ (ARR_SZ) 3)))
               (ag 'anext aset))
           (ag 'used_lst aset))
        (>= (mv-nth 1 (aset_find_val_from-loop-0 (1+ countdown) val aset idx (+ (ARR_SZ) 3)))
            (ARR_SZ)))
   (= (car (aset_find_val_from-loop-0 (1+ countdown) val aset idx (+ (ARR_SZ) 3)))
      (car (aset_find_val_from-loop-0 countdown val aset idx (+ (ARR_SZ) 3)))))
  :hints (("Subgoal *1/1.14" :use (:instance aset_find_val_from-loop-0-boundary-0-aux-1--thm))
          ("Subgoal *1/1.13" :use (:instance aset_find_val_from-loop-0-boundary-0-aux-2--thm))
          ("Subgoal *1/1.11" :use (:instance aset_find_val_from-loop-0-boundary-0-aux-3--thm))))


;; Subgoal *1/2'''

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-1-AUX-1--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (NOT (EQUAL (AG IDX (AG 'ANEXT ASET))
                    (AG 'USED_LST ASET)))
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3)))))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3)))
          (AG IDX (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 6)
  (:DIVE 1 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S
  (:CASESPLIT (EQUAL (SI (AG (AG IDX (AG 'ANEXT ASET))
                             (AG 'AVALS ASET))
                         64)
                     (SI VAL 64)))
  :S
  (:CASESPLIT (EQUAL (AG (AG IDX (AG 'ANEXT ASET))
                         (AG 'ANEXT ASET))
                     (AG IDX (AG 'ANEXT ASET))))
  :S :UP :S :TOP :BASH :S :UP
  :S :TOP :BASH :S :UP :S :TOP (:DIVE 1)
  (:= (+ (ARR_SZ) 3))
  :TOP (:CONTRAPOSE 6)
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0-OPENER--THM)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :UP :S
  (:CLAIM (< (AG IDX (AG 'ANEXT ASET)) (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :TOP :BASH))
 
;; Subgoal *1/1.6

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-1-AUX-2--THM
  (IMPLIES
   (AND (EQUAL (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))
                   (AG 'ANEXT ASET))
               (AG 'USED_LST ASET))
        (NOT (EQUAL (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))
                        (AG 'ANEXT ASET))
                    (AG 'USED_LST ASET)))
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
          (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))
              (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM
   (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
      (+ (ARR_SZ) 3))
  :HINTS
  (("Goal" :USE
    (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-RETVAL-LT-ARR_SZ-PLUS-3-MV-NTH-1-LT-ARR_SZ-PLUS-3--THM))))
  :BASH))

;; Subgoal *1/1.4

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-1-AUX-3--THM
  (IMPLIES
   (AND (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))
           (+ (ARR_SZ) 3))
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1
                    (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
          (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))
              (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM
   (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
      (+ (ARR_SZ) 3))
  :HINTS
  (("Goal" :USE
    (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-RETVAL-LT-ARR_SZ-PLUS-3-MV-NTH-1-LT-ARR_SZ-PLUS-3--THM))))
  :BASH))

;; Subgoal *1/3

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-1-AUX-4--THM
  (IMPLIES
   (AND (< IDX (ARR_SZ))
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1
                    (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
          (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))
              (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM
   (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
      (+ (ARR_SZ) 3))
  :HINTS
  (("Goal" :USE
    (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-RETVAL-LT-ARR_SZ-PLUS-3-MV-NTH-1-LT-ARR_SZ-PLUS-3--THM))))
  :BASH))


(defthmd aset_find_val_from-loop-0-boundary-1--thm
  (implies
   (and (asetp aset) (integerp countdown) (<= 0 countdown) (integerp idx) (< 0 idx) (< idx (ARR_SZ))
        (>= (mv-nth 1 (aset_find_val_from-loop-0 countdown val aset idx (+ (ARR_SZ) 3))) (+ (ARR_SZ) 3))
        (not (= (ag (car (aset_find_val_from-loop-0 countdown val aset idx (+ (ARR_SZ) 3)))
                    (ag 'anext aset))
                (ag 'used_lst aset)))
        (>= (mv-nth 1 (aset_find_val_from-loop-0 (1+ countdown) val aset idx (+ (ARR_SZ) 3)))
            (+ (ARR_SZ) 3)))
   (= (car (aset_find_val_from-loop-0 (1+ countdown) val aset idx (+ (ARR_SZ) 3)))
      (ag (car (aset_find_val_from-loop-0 countdown val aset idx (+ (ARR_SZ) 3))) (ag 'anext aset))))
  :hints (("Subgoal *1/2" :use (:instance aset_find_val_from-loop-0-boundary-1-aux-1--thm))
          ("Subgoal *1/1.6" :use (:instance aset_find_val_from-loop-0-boundary-1-aux-2--thm))
          ("Subgoal *1/1.4" :use (:instance aset_find_val_from-loop-0-boundary-1-aux-3--thm))
	  ("Subgoal *1/1.3" :use (:instance aset_find_val_from-loop-0-boundary-1-aux-4--thm))))


;; Subgoal *1/2'''

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-2-AUX-1--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (<= (ARR_SZ)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3))))
        (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3)))
           (+ (ARR_SZ) 3)))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3)))
          IDX))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (INTEGERP (+ (ARR_SZ) 3)))
  (:CLAIM (INTEGERP (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3))))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-INTEGERP--THM
                                    (COUNTDOWN 1)
                                    (RETVAL (+ (ARR_SZ) 3))))))
  (:CLAIM
   (NOT (= (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3)))
           (ARR_SZ)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-NE-ARR_SZ--THM
                                    (COUNTDOWN 1)
                                    (RETVAL (+ (ARR_SZ) 3))))))
  (:CLAIM
   (NOT (= (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3)))
        (+ (ARR_SZ) 1)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-NE-ARR_SZ-PLUS-1--THM
                                    (COUNTDOWN 1)
                                    (RETVAL (+ (ARR_SZ) 3))))))
  (:CLAIM (= (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET IDX (+ (ARR_SZ) 3)))
             (+ (ARR_SZ) 2)))
  (:CLAIM
   (= (SI (AG (AG IDX (AG 'ANEXT ASET))
              (AG 'AVALS ASET))
          64)
      (SI VAL 64))
   :HINTS (("Goal" :USE
            (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-COUNTDOWN-EQ-1-NO-MATCH-MV-NTH-1-NE-ARR_SZ-PLUS-2--THM))))
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S
  (:CASESPLIT (EQUAL (AG (AG IDX (AG 'ANEXT ASET))
                         (AG 'ANEXT ASET))
                     (AG IDX (AG 'ANEXT ASET))))
  :S :UP :S :TOP :BASH
  :S :UP :S :TOP :BASH))

;; Subgoal *1/1.7'

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-2-AUX-2--THM
  (IMPLIES
   (AND (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (INTEGERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX)))
        (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
           (+ (ARR_SZ) 3)))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
          (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :UP :UP
  (:CLAIM (NOT (EQUAL IDX (+ (ARR_SZ) 3))))
  :S :UP :S :TOP (:DIVE 2 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :UP :S :TOP :BASH))

;; Subgoal *1/1.3

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-2-AUX-3--THM
  (IMPLIES
   (AND (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (INTEGERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX)))
        (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
           (+ (ARR_SZ) 3)))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
          (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :UP :UP
  (:CLAIM (NOT (EQUAL IDX (+ (ARR_SZ) 3))))
  :S :UP :S :TOP (:DIVE 2 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :UP :S :TOP :BASH))

;; Subgoal *1/1.1''

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-2-AUX-4--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (INTEGERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (<= (+ (ARR_SZ) 3)
            (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX IDX)))
        (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
           (+ (ARR_SZ) 3)))
   (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX IDX))
          (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))))
  :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :UP :UP
  (:CLAIM (NOT (EQUAL IDX (+ (ARR_SZ) 3))))
  :S :UP :S :TOP (:DIVE 2 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :UP :S :TOP :BASH))


(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-2--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (<= 0 COUNTDOWN)
        (INTEGERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (<= (+ (ARR_SZ) 3) (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX (+ (ARR_SZ) 3))))
        (>= (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (1+ COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))
            (ARR_SZ))
        (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (1+ COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))
           (+ (ARR_SZ) 3)))
   (= (CAR (ASET_FIND_VAL_FROM-LOOP-0 (1+ COUNTDOWN) VAL ASET IDX (+ (ARR_SZ) 3)))
      (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET IDX (+ (ARR_SZ) 3)))))
  :hints (("Subgoal *1/2'''" :use (:instance aset_find_val_from-loop-0-boundary-2-aux-1--thm))
          ("Subgoal *1/1.7" :use (:instance aset_find_val_from-loop-0-boundary-2-aux-2--thm))
          ("Subgoal *1/1.3" :use (:instance aset_find_val_from-loop-0-boundary-2-aux-3--thm))
          ("Subgoal *1/1.1" :use (:instance aset_find_val_from-loop-0-boundary-2-aux-4--thm))))


;; ??? -list stuff starts here ???

;; Subgoal *1/1.5

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST-AUX-1-1--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< 0 (AG 'USED_LST ASET))
        (< (AG 'USED_LST ASET) (ARR_SZ))
        (NOT (EQUAL (USED_HEAD ASET) (AG 'USED_LST ASET)))
        (NOT (EQUAL (SI (AG (USED_HEAD ASET) (AG 'AVALS ASET)) 64)
                    (SI VAL 64)))
        (NOT (EQUAL (AG (USED_HEAD ASET)
                        (AG 'ANEXT ASET))
                    (USED_HEAD ASET)))
        (EQUAL (AG (AG 'USED_LST ASET)
                   (AG 'ANEXT ASET))
               (USED_HEAD ASET)))
   (MEMBER-EQUAL
    (CAR (ASET_FIND_VAL_FROM-LOOP-0 1 VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
    (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 5)
  (:DIVE 1 1 1)
  (:= (AG (AG 'USED_LST ASET)
          (AG 'ANEXT ASET)))
  :TOP (:CONTRAPOSE 5)
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0-OPENER--THM)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :UP
  :S (:CLAIM (< (USED_HEAD ASET) (EXPT 2 64)))
  :S :TOP :BASH))

;; Subgoal *1/1.6

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST-AUX-1-2--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (< 0 (AG 'USED_LST ASET))
        (< (AG 'USED_LST ASET) (ARR_SZ))
        (EQUAL
         (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
         (AG 'USED_LST ASET))
        (NOT (EQUAL (USED_HEAD ASET) (AG 'USED_LST ASET)))
        (NOT (EQUAL (SI (AG (USED_HEAD ASET) (AG 'AVALS ASET)) 64)
                    (SI VAL 64)))
        (NOT (EQUAL
              (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
              (AG 'USED_LST ASET)))
        (EQUAL (AG (AG 'USED_LST ASET)
                   (AG 'ANEXT ASET))
               (USED_HEAD ASET)))
   (MEMBER-EQUAL
    (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
    (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 8)
  (:DIVE 1 1 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 8)
  (:CASESPLIT (= 1 COUNTDOWN))
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0-OPENER--THM)
  (:DIVE 4)
  (:CLAIM (< (AG (AG 'USED_LST ASET)
                 (AG 'ANEXT ASET))
             (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :UP 
  (:DIVE 1)
  (:= 0)
  :UP (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :UP :S :TOP :BASH
  (:CLAIM (< 1 (+ -1 COUNTDOWN)))
  (:CLAIM
   (NOT (EQUAL
         (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
         (AG 'USED_LST ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-VAL-NOT-AT-USED_HEAD-CAR-NE-USED_LST--THM
                                    (COUNTDOWN (+ -1 COUNTDOWN))
                                    (IDX (AG 'USED_LST ASET))
                                    (RETVAL (+ (ARR_SZ) 3))))))
  :BASH))
   
;; Subgoal *1/1.2

(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST-AUX-1-3--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (< 0 (AG 'USED_LST ASET))
        (< (AG 'USED_LST ASET) (ARR_SZ))
        (MEMBER-EQUAL
         (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
         (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET))
        (NOT (EQUAL (USED_HEAD ASET) (AG 'USED_LST ASET)))
        (NOT (EQUAL (SI (AG (USED_HEAD ASET) (AG 'AVALS ASET)) 64)
                    (SI VAL 64)))
        (NOT (EQUAL (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
                    (AG 'USED_LST ASET)))
        (NOT (MEMBER-EQUAL
              (+ (ARR_SZ) 1)
              (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)))
        (NOT (EQUAL (AG 'USED_LST ASET) (+ (ARR_SZ) 1)))
        (NOT (EQUAL (AG (USED_HEAD ASET)
                        (AG 'ANEXT ASET))
             (USED_HEAD ASET)))
        (EQUAL (AG (AG 'USED_LST ASET)
                   (AG 'ANEXT ASET))
               (USED_HEAD ASET))
        (NOT (EQUAL (USED_HEAD ASET) (ARR_SZ)))
        (NOT (EQUAL (AG 'USED_LST ASET) (ARR_SZ))))
   (MEMBER-EQUAL
    (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
    (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 8)
  (:DIVE 1 1 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 8)
  (:CLAIM (MEMBER-EQUAL (USED_HEAD ASET)
                        (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-MEMBER-IDX--THM
                                    (COUNTDOWN (ARR_SZ))
                                    (IDX (USED_HEAD ASET))
                                    (TL (AG 'USED_LST ASET))))))
  (:CASESPLIT (= COUNTDOWN 1))
  (:DIVE 1 1 1)
  (:= 1)
  :UP
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0-OPENER--THM)
  :S (:DIVE 1)
  (:CLAIM (< (USED_HEAD ASET) (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :UP :UP :S :TOP :BASH
  (:CLAIM (< 1 COUNTDOWN))
  (:CASESPLIT
   (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
      (+ (ARR_SZ) 3)))
  (:CLAIM
   (= (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3))
      (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
   :HINTS (("Goal" :USE
            (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-MV-NTH-1-LT-ARR_SZ-PLUS-3-COUNTDOWN-PLUS-1--THM
                        (COUNTDOWN (+ -1 COUNTDOWN))
                        (IDX (AG 'USED_LST ASET))
                        (RETVAL (+ (ARR_SZ) 3))))))
  :BASH
  (:CASESPLIT
   (< (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 (1+ (+ -1 COUNTDOWN)) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
      (ARR_SZ)))
  (:CLAIM (INTEGERP (+ -1 COUNTDOWN)))
  (:CLAIM (<= 0 (+ -1 COUNTDOWN)))
  (:CLAIM
   (= (CAR (ASET_FIND_VAL_FROM-LOOP-0 (1+ (- COUNTDOWN 1)) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
      (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY--THM
                                    (IDX (AG 'USED_LST ASET))
                                    (COUNTDOWN (+ -1 COUNTDOWN))))))
  :BASH
  (:CASESPLIT
   (<= (+ (ARR_SZ) 3)
          (MV-NTH 1 (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))))
  (:CASESPLIT
   (= (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (1- COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
          (AG 'ANEXT ASET))
      (AG 'USED_LST ASET)))
  (:CLAIM
   (= (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
      (CAR (ASET_FIND_VAL_FROM-LOOP-0 (1- COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-0--THM
                                    (COUNTDOWN (1- COUNTDOWN))
                                    (IDX (AG 'USED_LST ASET))))))
  (:DIVE 1)
  (:= (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
  :TOP :BASH
  (:CLAIM
   (= (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
      (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (1- COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
          (AG 'ANEXT ASET)))
   :HINTS
   (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-1--THM
                             (COUNTDOWN (1- COUNTDOWN))
                             (IDX (AG 'USED_LST ASET))))))
  (:DIVE 1)
  (:= (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
          (AG 'ANEXT ASET)))
  :TOP
  (:CLAIM
   (INTEGERP (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))))
  (:CLAIM
   (< 0
      (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))))
  (:CLAIM (< (USED_HEAD ASET) (ARR_SZ)))
  (:CLAIM
   (< (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
      (ARR_SZ))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-CAR-LT-ARR_SZ--THM
                                    (COUNTDOWN (1- COUNTDOWN))
                                    (IDX (AG 'USED_LST ASET))
                                    (RETVAL (+ (ARR_SZ) 3))))))
  (:PROVE :HINTS
   (("Goal" :USE
     (:INSTANCE
      ASET-ANEXT-LIST-MEMBER-X-MEMBER-AG-X-ANEXT--THM
       (X (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
       (COUNTDOWN (ARR_SZ))
       (IDX (USED_HEAD ASET))
       (TL (AG 'USED_LST ASET))))))
  (:CONTRAPOSE 20)
  (:DIVE 1 2 1)
  (:= COUNTDOWN)
  :TOP (:CONTRAPOSE 20)
  (:CASESPLIT (= (AG (CAR (ASET_FIND_VAL_FROM-LOOP-0 (1- COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
                     (AG 'ANEXT ASET))
                 (AG 'USED_LST ASET)))
  (:CLAIM
   (= (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
      (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
   :HINTS
   (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-0--THM
                             (COUNTDOWN (1- COUNTDOWN))
                             (IDX (AG 'USED_LST ASET))))))
  (:DIVE 1)
  (:= (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
  :TOP :BASH
  (:CLAIM
   (=
    (CAR (ASET_FIND_VAL_FROM-LOOP-0 (+ -1 COUNTDOWN) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
    (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
   :HINTS (("Goal" :USE
            (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-BOUNDARY-2--THM
                        (COUNTDOWN (1- COUNTDOWN))
                        (IDX (AG 'USED_LST ASET))))))
  :BASH))


(defthm aset_find_val_from-loop-0-car-member-aset-used-list-aux-1--thm
  (implies
   (and (asetp aset)
        (< 0 countdown)
        ;; The next three make it aux-1
        (not (equal (used_head aset) (ag 'used_lst aset)))
        (not (= (si (ag (used_head aset) (ag 'avals aset)) 64)
                (si val 64)))
        (not (= (car (aset_find_val_from-loop-0 countdown val aset (ag 'used_lst aset) (+ (ARR_SZ) 3)))
                (ag 'used_lst aset)))
        (not (member-equal (+ (ARR_SZ) 1) (aset-used-list aset)))
        (aset-used-to-free-preconditionp aset))
   (member-equal
    (car (aset_find_val_from-loop-0 countdown val aset (ag 'used_lst aset) (+ (ARR_SZ) 3)))
    (aset-used-list aset)))
  :hints (("Subgoal *1/1.6" :use
           (:instance ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST-AUX-1-2--THM))
          ("Subgoal *1/1.5" :use
           (:instance ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST-AUX-1-1--THM))
          ("Subgoal *1/1.4" :use
           (:instance ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST-AUX-1-2--THM))
          ("Subgoal *1/1.3" :use
           (:instance ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST-AUX-1-2--THM))
          ("Subgoal *1/1.2" :use
           (:instance ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST-AUX-1-3--THM))
          ("Subgoal *1/1.1" :use
           (:instance ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST-AUX-1-3--THM))))


(DEFTHMD ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-USED-LIST ASET)
                                      (ASET-FREE-LIST ASET)
                                      (LIST (ARR_SZ))
                                      (LIST (+ (ARR_SZ) 1))))
        (ASET-USED-TO-FREE-PRECONDITIONP ASET)
	(NOT (= (USED_HEAD ASET) (AG 'USED_LST ASET))))
   (MEMBER-EQUAL
    (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
    (ASET-USED-LIST ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (ACL2-NUMBERP (AG 'USED_LST ASET)))
  (:CLAIM (< 0 (AG 'USED_LST ASET)))
  (:DIVE 2)
  (:REWRITE ASET-USED-LIST)
  :S :TOP
  (:CASESPLIT (<= COUNTDOWN 0))
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :UP :S :TOP :BASH
  (:CLAIM (NOT (EQUAL (USED_HEAD ASET) (FREE_HEAD ASET))))
  (:CASESPLIT (= (SI (AG (USED_HEAD ASET) (AG 'AVALS ASET)) 64)
                 (SI VAL 64)))
  (:CONTRAPOSE 18)
  (:DIVE 1 1 1 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 18)
  (:DIVE 1 1)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S 
  (:CASESPLIT (NOT (EQUAL (AG (AG (AG 'USED_LST ASET)
                              (AG 'ANEXT ASET))
                          (AG 'ANEXT ASET))
                      (AG (AG 'USED_LST ASET)
                          (AG 'ANEXT ASET)))))
  :S (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S (:CASESPLIT (< 0 (+ -1 COUNTDOWN)))
  :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :UP :UP
  (:CLAIM (NOT (EQUAL (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
  :S :UP :S :TOP :BASH
  :S :UP :S :TOP :BASH
  :S :UP :S :TOP :BASH
  (:CLAIM
   (NOT
    (= (CAR (ASET_FIND_VAL_FROM-LOOP-0 COUNTDOWN VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3)))
       (AG 'USED_LST ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-VAL-NOT-AT-USED_HEAD-CAR-NE-USED_LST--THM
                                    (IDX (AG 'USED_LST ASET))
                                    (RETVAL (+ (ARR_SZ) 3))))))
  (:PROVE :HINTS
          (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST-AUX-1--THM))))))


(DEFTHM ASET_FIND_VAL_FROM-MEMBER-ASET-USED-LIST--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ))
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-USED-LIST ASET) (ASET-FREE-LIST ASET)
                                      (LIST (ARR_SZ)) (LIST (+ (ARR_SZ) 1))))
        (ASET-USED-TO-FREE-PRECONDITIONP ASET))
   (MEMBER-EQUAL
    (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
    (ASET-USED-LIST ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CASESPLIT (= (USED_HEAD ASET) (AG 'USED_LST ASET)))
  (:DIVE 1)
  (:REWRITE ASET_FIND_VAL_FROM-LT-ARR_SZ-USED_HEAD-EQ-USED_LST--THM)
  :UP (:DIVE 2)
  (:REWRITE ASET-USED-LIST-HEAD-EQ-TAIL--THM)
  :TOP :BASH (:CONTRAPOSE 13)
  (:DIVE 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :TOP (:CONTRAPOSE 13)
  (:DIVE 1)
  (:REWRITE ASET_FIND_VAL_FROM)
  :S
  (:= (CAR (ASET_FIND_VAL_FROM-LOOP-0 (ARR_SZ) VAL ASET (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
  :TOP
  (:PROVE :HINTS
   (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LOOP-0-CAR-MEMBER-ASET-USED-LIST--THM
                             (COUNTDOWN (ARR_SZ))))))))


(DEFTHM ASET_FIND_VAL_FROM-NOT-MEMBER-ASET-FREE-LIST--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ))
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-USED-LIST ASET) (ASET-FREE-LIST ASET)
                              (LIST (ARR_SZ)) (LIST (+ (ARR_SZ) 1))))
        (ASET-USED-TO-FREE-PRECONDITIONP ASET))
   (NOT (MEMBER-EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                      (ASET-FREE-LIST ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (NOT (INTERSECTP-EQUAL (ASET-USED-LIST ASET) (ASET-FREE-LIST ASET))))
  (:CLAIM (MEMBER-EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                        (ASET-USED-LIST ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-MEMBER-ASET-USED-LIST--THM))))
  (:PROVE :HINTS (("Goal" :USE (:INSTANCE NOT-INTERSECTP-A-B-MEMBER-A-NOT-MEMBER-B--THM
                                           (X (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))
                                           (A (ASET-USED-LIST ASET))
                                           (B (ASET-FREE-LIST ASET))))))))


;; ???Move to before -list stuff if possible???

(DEFTHM ASET_FIND_VAL_FROM-NE-FREE_HEAD--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ))
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-USED-LIST ASET) (ASET-FREE-LIST ASET)
                              (LIST (ARR_SZ)) (LIST (+ (ARR_SZ) 1))))
        (ASET-USED-TO-FREE-PRECONDITIONP ASET))
   (NOT (= (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
           (FREE_HEAD ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CASESPLIT (<= (FREE_HEAD ASET) 0))
  :BASH
  (:CASESPLIT (<= (ARR_SZ) (FREE_HEAD ASET)))
  :BASH
  (:CLAIM (NOT (INTERSECTP-EQUAL (ASET-USED-LIST ASET)
                                 (ASET-FREE-LIST ASET))))
  (:CLAIM (MEMBER-EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                        (ASET-USED-LIST ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-MEMBER-ASET-USED-LIST--THM))))
  (:CLAIM (MEMBER-EQUAL (FREE_HEAD ASET) (ASET-FREE-LIST ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET-FREE-LIST-FREE_HEAD-MEMBER--THM))))
  (:PROVE :HINTS
          (("Goal" :USE (:INSTANCE NOT-INTERSECTP-A-B-MEMBER-A-MEMBER-B-NE--THM
                                    (X (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))
                                    (A (ASET-USED-LIST ASET))
                                    (Y (FREE_HEAD ASET))
                                    (B (ASET-FREE-LIST ASET))))))))


;; ??? Move before -list stuff if possible

(DEFTHM ASET_FIND_VAL_FROM-NE-FREE_LST--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ))
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-USED-LIST ASET) (ASET-FREE-LIST ASET)
                              (LIST (ARR_SZ)) (LIST (+ (ARR_SZ) 1))))
        (ASET-USED-TO-FREE-PRECONDITIONP ASET))
   (NOT (= (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
           (AG 'FREE_LST ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CASESPLIT (<= (AG 'FREE_LST ASET) 0))
  :BASH
  (:CASESPLIT (<= (ARR_SZ) (AG 'FREE_LST ASET)))
  :BASH
  (:CLAIM (NOT (INTERSECTP-EQUAL (ASET-USED-LIST ASET)
                                 (ASET-FREE-LIST ASET))))
  (:CLAIM (MEMBER-EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                        (ASET-USED-LIST ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-MEMBER-ASET-USED-LIST--THM))))
  (:CLAIM (MEMBER-EQUAL (AG 'FREE_LST ASET)
                        (ASET-FREE-LIST ASET)))
  (:PROVE :HINTS
          (("Goal" :USE (:INSTANCE NOT-INTERSECTP-A-B-MEMBER-A-MEMBER-B-NE--THM
                                    (X (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))
                                    (A (ASET-USED-LIST ASET))
                                    (Y (AG 'FREE_LST ASET))
                                    (B (ASET-FREE-LIST ASET))))))))


;; ??? move before -list stuff if possible???

(DEFTHM ASET_FIND_VAL_FROM-LT-ARR_SZ-AG-ANEXT-NE-FREE_HEAD--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
           (ARR_SZ))
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-USED-LIST ASET)
                                      (ASET-FREE-LIST ASET)
                                      (LIST (ARR_SZ))
                                      (LIST (+ (ARR_SZ) 1))))
        (ASET-USED-TO-FREE-PRECONDITIONP ASET))
   (NOT (EQUAL (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                   (AG 'ANEXT ASET))
               (FREE_HEAD ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (INTEGERP (AG 'USED_LST ASET)))
  (:CLAIM (< 0 (AG 'USED_LST ASET)))
  (:CLAIM (< (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (AG 'ANEXT ASET))
             (ARR_SZ)))
  (:CASESPLIT (<= (FREE_HEAD ASET) 0))
  :BASH
  (:CASESPLIT (<= (ARR_SZ) (FREE_HEAD ASET)))
  :BASH
  (:CLAIM (NOT (INTERSECTP-EQUAL (ASET-USED-LIST ASET)
                                 (ASET-FREE-LIST ASET))))
  (:CLAIM
   (MEMBER-EQUAL (FREE_HEAD ASET) (ASET-FREE-LIST ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET-FREE-LIST-FREE_HEAD-MEMBER--THM))))
  (:CLAIM
   (MEMBER-EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (ASET-USED-LIST ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-MEMBER-ASET-USED-LIST--THM))))
  (:CONTRAPOSE 20)
  (:DIVE 1 2)
  (:REWRITE ASET-USED-LIST-OPENER--THM)
  :TOP (:CONTRAPOSE 20)
  (:CASESPLIT (= (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (AG 'USED_LST ASET)))
  :BASH
  (:CASESPLIT (= (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     (AG 'ANEXT ASET))
                 (AG 'USED_LST ASET)))
  :BASH
  (:CLAIM (MEMBER-EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                        (ASET-ANEXT-LIST (ARR_SZ)
                                         (USED_HEAD ASET)
                                         (AG 'USED_LST ASET)
                                         ASET)))
  (:CLAIM
   (MEMBER-EQUAL (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     (AG 'ANEXT ASET))
                 (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET))
   :HINTS
    (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-MEMBER-X-MEMBER-AG-X-ANEXT--THM
                              (X (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))
                              (COUNTDOWN (ARR_SZ))
                              (IDX (USED_HEAD ASET))
                              (TL (AG 'USED_LST ASET))))))
  (:CLAIM (MEMBER-EQUAL (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                            (AG 'ANEXT ASET))
                        (ASET-USED-LIST ASET)))
  (:PROVE :HINTS
   (("Goal" :USE (:INSTANCE NOT-INTERSECTP-A-B-MEMBER-A-MEMBER-B-NE--THM
                             (X (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                    (AG 'ANEXT ASET)))
                             (A (ASET-USED-LIST ASET))
                             (Y (FREE_HEAD ASET))
                             (B (ASET-FREE-LIST ASET))))))))


;; ??? Move before -list stuff if possible

(DEFTHM ASET_FIND_VAL_FROM-LT-ARR_SZ-AG-ANEXT-NE-FREE_LST--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ))
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-USED-LIST ASET)
                                      (ASET-FREE-LIST ASET)
                                      (LIST (ARR_SZ))
                                      (LIST (+ (ARR_SZ) 1))))
        (ASET-USED-TO-FREE-PRECONDITIONP ASET))
   (NOT (EQUAL (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                   (AG 'ANEXT ASET))
               (AG 'FREE_LST ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (INTEGERP (AG 'USED_LST ASET)))
  (:CLAIM (< 0 (AG 'USED_LST ASET)))
  (:CLAIM (< (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (AG 'ANEXT ASET))
             (ARR_SZ)))
  (:CASESPLIT (<= (AG 'FREE_LST ASET) 0))
  :BASH
  (:CASESPLIT (<= (ARR_SZ) (AG 'FREE_LST ASET)))
  :BASH
  (:CLAIM (NOT (INTERSECTP-EQUAL (ASET-USED-LIST ASET)
                                 (ASET-FREE-LIST ASET))))
  (:CLAIM
   (MEMBER-EQUAL (AG 'FREE_LST ASET) (ASET-FREE-LIST ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET-FREE-LIST-FREE_HEAD-MEMBER--THM))))
  (:CLAIM
   (MEMBER-EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (ASET-USED-LIST ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-MEMBER-ASET-USED-LIST--THM))))
  (:CONTRAPOSE 20)
  (:DIVE 1 2)
  (:REWRITE ASET-USED-LIST-OPENER--THM)
  :TOP (:CONTRAPOSE 20)
  (:CASESPLIT (= (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (AG 'USED_LST ASET)))
  :BASH
  (:CASESPLIT (= (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     (AG 'ANEXT ASET))
                 (AG 'USED_LST ASET)))
  :BASH
  (:CLAIM (MEMBER-EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                        (ASET-ANEXT-LIST (ARR_SZ)
                                         (USED_HEAD ASET)
                                         (AG 'USED_LST ASET)
                                         ASET)))
  (:CLAIM
   (MEMBER-EQUAL (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     (AG 'ANEXT ASET))
                 (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET))
   :HINTS
    (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-MEMBER-X-MEMBER-AG-X-ANEXT--THM
                              (X (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))
                              (COUNTDOWN (ARR_SZ))
                              (IDX (USED_HEAD ASET))
                              (TL (AG 'USED_LST ASET))))))
  (:CLAIM (MEMBER-EQUAL (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                            (AG 'ANEXT ASET))
                        (ASET-USED-LIST ASET)))
  (:PROVE :HINTS
   (("Goal" :USE (:INSTANCE NOT-INTERSECTP-A-B-MEMBER-A-MEMBER-B-NE--THM
                             (X (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                    (AG 'ANEXT ASET)))
                             (A (ASET-USED-LIST ASET))
                             (Y (AG 'FREE_LST ASET))
                             (B (ASET-FREE-LIST ASET))))))))


;; AP
(DEFTHMD ASET_FIND_VAL_FROM-ASET-USED-LIST-APPEND--THM
  (IMPLIES
   (AND (ASETP ASET)
        (ASET-USED-TO-FREE-PRECONDITIONP ASET)
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-USED-LIST ASET)
                                      (ASET-FREE-LIST ASET)
                                      (LIST (ARR_SZ))
                                      (LIST (+ (ARR_SZ) 1))))
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
           (ARR_SZ)))
   (= (ASET-USED-LIST ASET)
      (APPEND (ASET-ANEXT-LIST (ARR_SZ)
                               (USED_HEAD ASET)
                               (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                               ASET)
              (LIST (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))
              (ASET-ANEXT-LIST (ARR_SZ)
                               (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                   (AG 'ANEXT ASET))
                               (USED_HEAD ASET)
                               ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (INTEGERP (AG 'USED_LST ASET)))
  (:CLAIM (< 0 (AG 'USED_LST ASET)))
  (:CLAIM (< (AG 'USED_LST ASET) (ARR_SZ)))
  (:CLAIM (INTEGERP (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-INTEGERP--THM
                                     (PREVI (USED_HEAD ASET))))))
  (:CLAIM (< 0 (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-GT-0--THM
                                     (PREVI (AG 'USED_LST ASET))))))
  (:CLAIM (INTEGERP (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                        (AG 'ANEXT ASET))))
  (:CLAIM (< 0 (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                   (AG 'ANEXT ASET)))
    :HINTS (("Goal" :USE (:INSTANCE ASET-AG-INDEX-OF-ANEXT-GT-0--THM
                                     (IDX (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))))))
  (:CLAIM (< (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (AG 'ANEXT ASET))
             (ARR_SZ))
     :HINTS (("Goal" :USE (:INSTANCE ASET-AG-INDEX-OF-ANEXT-LT-ARR_SZ--THM
                                      (IDX (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))))))
  (:CLAIM (MEMBER-EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                        (ASET-USED-LIST ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-MEMBER-ASET-USED-LIST--THM))))
  (:CASESPLIT (= (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (AG 'USED_LST ASET)))
  (:DIVE 2 1 3)
  (:= (AG 'USED_LST ASET))
  :UP :UP (:DIVE 2 1 1)
  (:= (AG 'USED_LST ASET))
  :UP :UP (:DIVE 2 2 1)
  (:= (AG 'USED_LST ASET))
  :UP (:= (USED_HEAD ASET))
  :UP (:REWRITE ASET-ANEXT-LIST)
  :S :UP :S :UP :UP (:DIVE 1)
  (:REWRITE ASET-USED-LIST)
  (:S :HANDS-OFF (ARR_SZ))
  :TOP :BASH
  (:PROVE :HINTS
   (("Goal" :USE (:INSTANCE ASET-USED-LIST-MEMBER-X-APPEND--THM
                             (X (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))))))))

(in-theory (disable aset_find_val_from-loop-0 aset_find_val_from))
